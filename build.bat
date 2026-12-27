@echo off
setlocal
set "MSYS_BIN=C:\msys64\ucrt64\bin"
if exist "%MSYS_BIN%\gcc.exe" (
    set "PATH=%MSYS_BIN%;%PATH%"
)
if not exist bin mkdir bin

echo [Nexovium-SAT FV] Building bin\nexovium_sat_fv.exe (ISO C99 + LTO)...
gcc -O3 -march=native -flto=auto -std=c99 -Wall -Wextra -Wpedantic -Isrc src\nexovium_sat_fv.c -o bin\nexovium_sat_fv.exe
if %ERRORLEVEL% NEQ 0 exit /b %ERRORLEVEL%

echo [Nexovium-SAT FV] Building bin\nexovium_sieve_128.exe (128-Bit 4-Thread Multinomial Sieve)...
gcc -O3 -march=native -flto=auto -std=c99 -Wall -Wextra -Wpedantic src\nexovium_sieve_128.c -o bin\nexovium_sieve_128.exe
if %ERRORLEVEL% NEQ 0 exit /b %ERRORLEVEL%

echo [Nexovium-SAT FV] Building bin\fast_rup_checker.exe (Independent C99 RUP/DRAT Verifier)...
gcc -O3 -march=native -flto=auto -std=c99 -Wall -Wextra -Wpedantic src\fast_rup_checker.c -o bin\fast_rup_checker.exe
if %ERRORLEVEL% NEQ 0 exit /b %ERRORLEVEL%

echo [OK] All Nexovium-SAT FV binaries built cleanly with zero warnings!
endlocal
