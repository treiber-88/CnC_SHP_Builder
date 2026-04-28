@echo off
echo Starting CnC Asset Creator...
python "%~dp0CnC_Asset_Creator.py"
if errorlevel 1 (
    echo.
    echo Error: make sure Pillow is installed.
    echo Run:  pip install Pillow
    pause
)
