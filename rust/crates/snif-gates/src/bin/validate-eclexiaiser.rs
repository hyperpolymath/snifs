// SPDX-License-Identifier: MPL-2.0
//! Validate the energy budget manifest with the same parser locally and in CI.

use std::{env, fs, path::PathBuf, process::ExitCode};
use toml::Value;

fn field<'a>(table: &'a Value, key: &str) -> Option<&'a str> {
    table
        .get(key)?
        .as_str()
        .map(str::trim)
        .filter(|text| !text.is_empty())
}

fn validate(text: &str) -> Result<String, String> {
    let manifest = text.parse::<toml::Table>().map_err(|err| err.to_string())?;
    let project = manifest
        .get("project")
        .and_then(|table| field(table, "name"))
        .ok_or("project.name is required")?;
    let functions = manifest
        .get("functions")
        .and_then(Value::as_array)
        .filter(|entries| !entries.is_empty())
        .ok_or("at least one [[functions]] entry is required")?;
    for (index, entry) in functions.iter().enumerate() {
        let name =
            field(entry, "name").ok_or_else(|| format!("function {} needs a name", index + 1))?;
        field(entry, "source").ok_or_else(|| format!("function {name} has no source path"))?;
    }
    Ok(format!(
        "Valid: {project} ({} function(s))",
        functions.len()
    ))
}

fn main() -> ExitCode {
    let mut args = env::args_os().skip(1);
    let path = args
        .next()
        .map_or_else(|| PathBuf::from("eclexiaiser.toml"), PathBuf::from);
    if args.next().is_some() {
        eprintln!("usage: validate-eclexiaiser [path]");
        return ExitCode::from(2);
    }
    match fs::read_to_string(&path)
        .map_err(|err| err.to_string())
        .and_then(|text| validate(&text))
    {
        Ok(summary) => {
            println!("{summary}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("{}: {error}", path.display());
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::validate;

    #[test]
    fn manifest_requires_a_named_project_and_complete_functions() {
        let valid = "project.name = 'demo'\n[[functions]]\nname = 'build'\nsource = 'build.zig'\n";
        assert!(validate(valid).is_ok());
        for invalid in [
            valid.replace("'demo'", "' '"),
            valid.replace("'build'", "2"),
            valid.replace("'build.zig'", "''"),
            format!("{valid}[[functions]]\nname = 'second'"),
            format!("{valid}source = 'duplicate'"),
            "project.name = 'demo'\nfunctions = []".to_owned(),
            "project.name = 'demo'\nfunctions = [1]".to_owned(),
        ] {
            assert!(validate(&invalid).is_err(), "accepted {invalid}");
        }
    }
}
