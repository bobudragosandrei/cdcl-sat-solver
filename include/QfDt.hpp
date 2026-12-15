#pragma once
#include "QfLia.hpp"
#include <string>
namespace dt {
lia::Result solveFile(const std::string& path);
bool isQfDtFile(const std::string& path);
}
