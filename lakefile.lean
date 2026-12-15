import Lake
open Lake DSL

/- Lean's standalone exporter looks up an entire module hierarchy in one directory.
   Only when this package is checked out as part of the main development, put its
   Lean artifacts in that project's build tree. Standalone builds use Lake defaults. -/
private def outputDir : System.FilePath := Id.run do
  unless get_config? enShared == some "true" do return defaultLeanLibDir
  let some packages := (__dir__).parent | return defaultLeanLibDir
  let some lake := packages.parent | return defaultLeanLibDir
  unless packages.fileName == some "packages" && lake.fileName == some ".lake" do
    return defaultLeanLibDir
  return lake / "build" / "lib" / "lean"

package enReleaseDegreeEvidence where
  leanLibDir := outputDir

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"
require enReleaseFoundation from git "https://github.com/methuku-git-hub/erdos-nesetril-lean-foundation.git" @ "f9c15c4fb7bcbc5d6c754ffa5b66e1484367b6dd"

private def moduleGlob (line : String) : Glob :=
  if line.endsWith ".*" then .andSubmodules (line.dropEnd 2).toString.toName
  else if line.endsWith ".+" then .submodules (line.dropEnd 2).toString.toName
  else .one line.toName

@[default_target]
lean_lib enReleaseDegreeEvidenceSources1 where
  roots := #[]
  globs := ((include_str "modules.txt").trimAscii.toString.splitOn "\n").toArray.map moduleGlob
