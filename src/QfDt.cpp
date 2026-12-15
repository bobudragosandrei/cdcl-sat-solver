#include "QfDt.hpp"
#include "Solver.hpp"
#include <algorithm>
#include <cctype>
#include <fstream>
#include <functional>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>
namespace dt {
namespace {
struct Unsupported : std::runtime_error {using std::runtime_error::runtime_error;};
struct S {std::string atom; std::vector<S> args; bool list=false;};
std::vector<std::string> tokenize(const std::string& source) {
    std::vector<std::string> t;
    for(size_t i=0;i<source.size();) {
        if(std::isspace(static_cast<unsigned char>(source[i]))) {++i;continue;}
        if(source[i]==';'){while(i<source.size() && source[i]!='\n')++i;continue;}
        if(source[i]=='(' || source[i]==')'){t.emplace_back(1,source[i++]);continue;}
        if(source[i]=='|') {
            auto start=++i;while(i<source.size()&&source[i]!='|')++i;
            if(i==source.size())throw Unsupported("Unclosed quoted symbol");
            t.push_back(source.substr(start,i-start));++i;continue;
        }
        if(source[i]=='"') {
            const auto start=i++;bool escaped=false;
            while(i<source.size()) {
                if(!escaped && source[i]=='"'){++i;break;}
                if(!escaped && source[i]=='\\')escaped=true;else escaped=false;
                ++i;
            }
            t.push_back(source.substr(start,i-start));continue;
        }
        auto start=i;
        while(i<source.size() && !std::isspace(static_cast<unsigned char>(source[i])) &&
              source[i]!='(' && source[i]!=')' && source[i]!=';')++i;
        t.push_back(source.substr(start,i-start));
    }
    return t;
}
S parse(const std::vector<std::string>&t,size_t&i) {
    if(i==t.size()||t[i]==")")throw Unsupported("Unexpected end or closing parenthesis");
    if(t[i]!="(")return {t[i++],{},false};
    ++i;S s;s.list=true;
    while(i<t.size() && t[i]!=")")s.args.push_back(parse(t,i));
    if(i==t.size())throw Unsupported("Unclosed SMT expression");
    ++i;return s;
}
std::string repr(const S&s) {
    if(!s.list)return s.atom;
    std::string x="(";
    for(size_t i=0;i<s.args.size();++i) {if(i)x+=" ";x+=repr(s.args[i]);}
    return x+")";
}
std::string op(const S&s) {
    if(!s.list||s.args.empty()||s.args[0].list)throw Unsupported("Expected application: "+repr(s));
    return s.args[0].atom;
}
std::string sym(const S&s) {
    if(s.list)throw Unsupported("Expected symbol: "+repr(s));
    return s.atom;
}
std::vector<S> commands(const std::string&source) {
    auto t=tokenize(source);size_t i=0;std::vector<S> cmds;
    while(i<t.size())cmds.push_back(parse(t,i));
    return cmds;
}
struct Ctor {std::string name,sort;std::vector<std::string> fields,selectors;};
struct Term {
    // kind 0=constant, 1=constructor, 2=selector
    int kind=0,ctor=-1,field=-1;
    std::string name,sort,key;
    std::vector<int> args;
};
struct Atom {bool tester=false;int a=-1,b=-1,ctor=-1;std::string label;};
struct Build {
    std::map<std::string,std::vector<int>> constructors;
    std::vector<Ctor> ctors;
    std::map<std::string,int> ctorNames,selectorCtor,selectorField;
    std::map<std::string,std::string> symbols;
    std::vector<std::string> declarations;
    std::vector<Term> terms;
    std::map<std::string,int> termByKey;
    std::vector<Atom> atoms;
    std::map<std::string,int> atomByKey;
    sat::CnfFormula formula;
    int next=1,checks=0;
    std::vector<int> atomSat;
    int v(){return next++;}
    int fixed(bool b){int id=v();formula.clauses.push_back({b?id:-id});return id;}
    int combine(bool andMode,const std::vector<int>& xs) {
        if(xs.empty())return fixed(andMode);
        if(xs.size()==1)return xs.front();
        int id=v();sat::Clause clause{andMode?id:-id};
        for(int a:xs) {
            formula.clauses.push_back(andMode?sat::Clause{-id,a}:sat::Clause{id,-a});
            clause.push_back(andMode?-a:a);
        }
        formula.clauses.push_back(std::move(clause));return id;
    }
    int internTerm(Term value) {
        const auto it=termByKey.find(value.key);
        if(it!=termByKey.end())return it->second;
        int id=static_cast<int>(terms.size());termByKey[value.key]=id;
        terms.push_back(std::move(value));return id;
    }
    void declaration(const S&cmd) {
        std::string operation=op(cmd);
        if(operation=="declare-datatype") {
            if(cmd.args.size()!=3 || cmd.args[2].list==false)throw Unsupported("Bad declare-datatype");
            std::string sort=sym(cmd.args[1]);
            if(constructors.count(sort))throw Unsupported("Duplicate datatype sort "+sort);
            constructors[sort]={};
            for(const S&item:cmd.args[2].args) {
                if(!item.list||item.args.empty())throw Unsupported("Bad datatype constructor");
                Ctor c;c.name=sym(item.args[0]);c.sort=sort;
                if(ctorNames.count(c.name))throw Unsupported("Overloaded constructor names unsupported");
                for(size_t j=1;j<item.args.size();++j) {
                    const auto&f=item.args[j];
                    if(!f.list||f.args.size()!=2)throw Unsupported("Bad datatype field");
                    const std::string field=sym(f.args[0]),type=sym(f.args[1]);
                    if(selectorCtor.count(field))throw Unsupported("Overloaded selectors unsupported");
                    c.selectors.push_back(field);c.fields.push_back(type);
                }
                int id=static_cast<int>(ctors.size());
                for(size_t j=0;j<c.selectors.size();++j) {
                    selectorCtor[c.selectors[j]]=id;selectorField[c.selectors[j]]=static_cast<int>(j);
                }
                ctorNames[c.name]=id;ctors.push_back(c);constructors[sort].push_back(id);
            }
            if(constructors[sort].empty())throw Unsupported("Empty datatype");
        } else if(operation=="declare-const"||operation=="declare-fun") {
            if(cmd.args.size()!=(operation=="declare-const"?3u:4u))
                throw Unsupported("Invalid nullary declaration");
            if(operation=="declare-fun"&&(!cmd.args[2].list||!cmd.args[2].args.empty()))
                throw Unsupported("Only nullary datatype functions supported");
            const std::string name=sym(cmd.args[1]);
            const std::string sort=sym(cmd.args[operation=="declare-const"?2:3]);
            if(symbols.count(name)||ctorNames.count(name)||selectorCtor.count(name))
                throw Unsupported("Duplicate symbol "+name);
            symbols[name]=sort;declarations.push_back(name);
        }
    }
    void validateDeclarations() {
        if(constructors.empty())throw Unsupported("QF_DT requires a declared datatype");
        for(const Ctor&c:ctors)for(auto&field:c.fields)
            if(!constructors.count(field))throw Unsupported("Only datatype-valued fields supported: "+field);
        for(auto&[name,sort]:symbols)
            if(!constructors.count(sort))throw Unsupported("Undeclared datatype sort "+sort);
        for(auto&[sort,ids]:constructors) {
            bool ground=false;
            for(int id:ids)if(ctors[id].fields.empty())ground=true;
            if(!ground)throw Unsupported("Each datatype currently needs a nullary base constructor");
        }
    }
    int term(const S&s) {
        if(!s.list) {
            auto variable=symbols.find(s.atom);
            if(variable!=symbols.end())return internTerm({0,-1,-1,s.atom,variable->second,"var:"+s.atom,{}});
            auto id=ctorNames.find(s.atom);
            if(id!=ctorNames.end()&&ctors[id->second].fields.empty())
                return internTerm({1,id->second,-1,s.atom,ctors[id->second].sort,"ctor:"+s.atom,{}});
            throw Unsupported("Undeclared datatype term "+repr(s));
        }
        if(op(s)=="as" && s.args.size()==3) {
            const auto id=ctorNames.find(sym(s.args[1]));
            if(id==ctorNames.end()||ctors[id->second].sort!=sym(s.args[2])||!ctors[id->second].fields.empty())
                throw Unsupported("Unsupported qualified constructor");
            return term(s.args[1]);
        }
        const std::string name=op(s);
        auto id=ctorNames.find(name);
        if(id!=ctorNames.end()) {
            const Ctor&c=ctors[id->second];
            if(s.args.size()!=c.fields.size()+1)throw Unsupported("Constructor arity mismatch "+name);
            std::vector<int> children;
            for(size_t j=0;j<c.fields.size();++j) {
                int child=term(s.args[j+1]);
                if(terms[child].sort!=c.fields[j])throw Unsupported("Constructor sort mismatch "+name);
                children.push_back(child);
            }
            return internTerm({1,id->second,-1,name,c.sort,"ctor:"+repr(s),children});
        }
        auto selector=selectorCtor.find(name);
        if(selector!=selectorCtor.end()) {
            if(s.args.size()!=2)throw Unsupported("Selector arity mismatch");
            int input=term(s.args[1]),c=selector->second,field=selectorField.at(name);
            if(terms[input].sort!=ctors[c].sort)throw Unsupported("Selector domain mismatch");
            return internTerm({2,c,field,name,ctors[c].fields[field],"selector:"+repr(s),{input}});
        }
        throw Unsupported("Unsupported datatype term "+repr(s));
    }
    int literalAtom(Atom a,const std::string&key) {
        if(auto it=atomByKey.find(key);it!=atomByKey.end())return atomSat[it->second];
        int i=static_cast<int>(atoms.size());
        a.label=key;atoms.push_back(std::move(a));atomByKey[key]=i;
        int id=v();atomSat.push_back(id);return id;
    }
    int boolean(const S&s) {
        if(!s.list) {
            if(s.atom=="true")return fixed(true);
            if(s.atom=="false")return fixed(false);
            throw Unsupported("Non-Boolean symbol "+s.atom);
        }
        if(s.args.empty())throw Unsupported("Empty application");
        if(s.args[0].list) {
            const S&test=s.args[0];
            if(op(test)!="_"||test.args.size()!=3||sym(test.args[1])!="is"||s.args.size()!=2)
                throw Unsupported("Unsupported indexed datatype operator");
            auto it=ctorNames.find(sym(test.args[2]));
            if(it==ctorNames.end())throw Unsupported("Unknown constructor tester");
            int x=term(s.args[1]);
            if(terms[x].sort!=ctors[it->second].sort)throw Unsupported("Tester sort mismatch");
            return literalAtom({true,x,-1,it->second,{}},"(is "+sym(test.args[2])+" "+repr(s.args[1])+")");
        }
        std::string operation=op(s);std::vector<int> xs;
        if(operation=="and"||operation=="or") {
            for(size_t i=1;i<s.args.size();++i)xs.push_back(boolean(s.args[i]));
            return combine(operation=="and",xs);
        }
        if(operation=="not") {
            if(s.args.size()!=2)throw Unsupported("not arity");return -boolean(s.args[1]);
        }
        if(operation=="=>"||operation=="xor") {
            if(s.args.size()!=3)throw Unsupported(operation+" arity");
            int a=boolean(s.args[1]),b=boolean(s.args[2]);
            if(operation=="=>")return combine(false,{-a,b});
            return combine(false,{combine(true,{a,-b}),combine(true,{-a,b})});
        }
        if(operation=="="||operation=="distinct") {
            if(s.args.size()<3)throw Unsupported("Equality expects operands");
            std::vector<int> compare;
            auto eq=[&](size_t i,size_t j){
                int a=term(s.args[i]),b=term(s.args[j]);
                if(terms[a].sort!=terms[b].sort)throw Unsupported("Equality sort mismatch");
                if(b<a)std::swap(a,b);
                int p=literalAtom({false,a,b,-1,{}},"(= "+std::to_string(a)+" "+std::to_string(b)+")");
                return operation=="="?p:-p;
            };
            if(operation=="=")for(size_t j=2;j<s.args.size();++j)compare.push_back(eq(j-1,j));
            else for(size_t i=1;i<s.args.size();++i)
                    for(size_t j=i+1;j<s.args.size();++j)compare.push_back(eq(i,j));
            return combine(true,compare);
        }
        throw Unsupported("Unsupported Boolean expression "+repr(s));
    }
    explicit Build(const std::vector<S>& cmds) {
        // Types first, then declarations; references may follow their datatype declaration.
        for(const auto&c:cmds)if(op(c)=="declare-datatype")declaration(c);
        for(const auto&c:cmds)if(op(c)=="declare-const"||op(c)=="declare-fun")declaration(c);
        validateDeclarations();
        for(const auto&c:cmds) {
            auto name=op(c);
            if(name=="set-logic") {
                if(c.args.size()!=2||sym(c.args[1])!="QF_DT")
                    throw Unsupported("Expected (set-logic QF_DT)");
            } else if(name=="assert") {
                if(c.args.size()!=2)throw Unsupported("assert arity");
                formula.clauses.push_back({boolean(c.args[1])});
            } else if(name=="check-sat") {
                if(c.args.size()!=1)throw Unsupported("check-sat-assuming unsupported");++checks;
            } else if(name=="get-model"||name=="exit"||name=="set-option"||name=="set-info"
                      ||name=="declare-const"||name=="declare-fun"||name=="declare-datatype") {
                continue;
            } else throw Unsupported("Unsupported command "+name);
        }
        if(checks!=1)throw Unsupported("Exactly one check-sat required");
        formula.variableCount=next-1;
        if(terms.size()>70||atoms.size()>100)throw Unsupported("Native datatype resource limit exceeded");
    }
};
