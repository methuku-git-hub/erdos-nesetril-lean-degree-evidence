module

public import EN.Certificate.ReplayContributionSupport
public import EN.Certificate.ReplayDegreeRows.Rows18224

@[expose] public section

namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows18224

open EN.Certificate.ReplayDegreeRows.Rows18224

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  rowCanonical0

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 0 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  rowCanonical2

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 0 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  rowCanonical4

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 4 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  rowCanonical6

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows18224
