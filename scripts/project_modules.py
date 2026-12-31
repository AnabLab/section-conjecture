"""Project targets shared by the build planner, Lake and the Lean checker."""
import os
from pathlib import Path
import re
import subprocess
import sys

# Unquoted project identifiers, as used in the generated import file.
NAME = re.compile(r"SectionConjecture(?:\.[^\W\d]\w*)*")


def checked(names):
    result = list(names)
    for name in result:
        if not NAME.fullmatch(name):
            raise ValueError(f"Unsupported project module {name!r}")
    return result


def all_modules():
    """Match the full checker's source order, keeping each path intact."""
    def fail(error):
        raise error

    root = Path("SectionConjecture")
    top = root.with_suffix(".lean")
    if top.is_symlink() or not top.is_file() or root.is_symlink() or not root.is_dir():
        raise ValueError("Expected the project directory and SectionConjecture.lean")
    paths = []
    for folder, dirs, files in os.walk(root, onerror=fail):
        for directory in dirs:
            if (Path(folder) / directory).is_symlink():
                raise ValueError(f"Unexpected symlink in {folder!r}")
        for name in files:
            if name.endswith(".lean"):
                path = Path(folder) / name
                if path.is_symlink() or not path.is_file() or any("." in p for p in path.with_suffix("").parts):
                    raise ValueError(f"Unsupported project path {str(path)!r}")
                paths.append(path.as_posix())
    return checked(path[:-5].replace("/", ".") for path in sorted(paths))


def targets(value):
    # Light builds write one space-separated line to the job output.
    names = value.split(" ")
    return checked(names)


def main(action):
    if action == "validate":
        all_modules()
    elif action == "build":
        subprocess.run(["lake", "build", *targets(os.environ["CHECK_MODULES"])], check=True)
    elif action == "imports":
        value = os.environ.get("CHECK_MODULES")
        for name in targets(value) if value else all_modules():
            print("import", name)
    else:
        raise ValueError(f"Unknown action {action!r}")


if __name__ == "__main__":
    try:
        main(sys.argv[1])
    except (OSError, ValueError) as error:
        sys.exit(str(error))
