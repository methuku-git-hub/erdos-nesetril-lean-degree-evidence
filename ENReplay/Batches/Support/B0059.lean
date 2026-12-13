module
public import EN.Certificate.ReplayContributionSupport
public import ENReplay.Batches.Degree.B0236
public import ENReplay.Batches.Degree.B0237
public import ENReplay.Batches.Degree.B0238
public import ENReplay.Batches.Degree.B0239

@[expose] public section

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows15104

open EN.Certificate.ReplayDegreeRows.Rows15104

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 1 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 0 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 1 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 0 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 3 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  rowCanonical5

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 1 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 1 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 2 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 3 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  rowCanonical11

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 5 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 0 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 1 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows15104
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows15120

open EN.Certificate.ReplayDegreeRows.Rows15120

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 2 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 3 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 4 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 5 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 0 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 1 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 2 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 3 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  rowCanonical7

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 5 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 0 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 1 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 2 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 3 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  rowCanonical13

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 5 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows15120
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows15136

open EN.Certificate.ReplayDegreeRows.Rows15136

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 0 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 1 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 2 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 3 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  rowCanonical3

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 5 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 0 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 1 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 2 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 3 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 4 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 5 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 0 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 1 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 2 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 3 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows15136
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows15152

open EN.Certificate.ReplayDegreeRows.Rows15152

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 5 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 0 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 1 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 2 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 3 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 4 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 5 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 1 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 2 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 3 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  rowCanonical11

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 5 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 0 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 1 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows15152
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows15168

open EN.Certificate.ReplayDegreeRows.Rows15168

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 2 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 3 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 4 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 5 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 0 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 1 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 2 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 3 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 4 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 5 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 0 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 1 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 2 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 3 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 4 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 5 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows15168
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows15184

open EN.Certificate.ReplayDegreeRows.Rows15184

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 0 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 1 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 2 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 3 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 4 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 5 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 0 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 1 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 2 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 3 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 4 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 5 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 0 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 1 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 2 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 3 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows15184
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows15200

open EN.Certificate.ReplayDegreeRows.Rows15200

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 4 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 5 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 0 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 1 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 2 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 3 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  rowCanonical5

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 5 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 1 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 2 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 3 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  rowCanonical11

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 5 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 0 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 1 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows15200
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows15216

open EN.Certificate.ReplayDegreeRows.Rows15216

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 2 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 3 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  rowCanonical1

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 5 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 0 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 1 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 2 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 3 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 4 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 5 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 0 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 1 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 2 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 3 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  rowCanonical13

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 5 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows15216
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows15232

open EN.Certificate.ReplayDegreeRows.Rows15232

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 0 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 1 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 2 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 3 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  rowCanonical3

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 5 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 0 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 1 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 2 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 3 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  rowCanonical9

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 5 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 0 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 1 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 2 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 3 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows15232
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows15248

open EN.Certificate.ReplayDegreeRows.Rows15248

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 4 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 5 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 0 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 1 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 2 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 3 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  rowCanonical5

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 5 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 1 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 2 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 3 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  rowCanonical11

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 5 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 0 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 1 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows15248
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows15264

open EN.Certificate.ReplayDegreeRows.Rows15264

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 2 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 3 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 4 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 5 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 0 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 1 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 2 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 3 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  rowCanonical7

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 5 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 0 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 1 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 2 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 3 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 4 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 5 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows15264
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows15280

open EN.Certificate.ReplayDegreeRows.Rows15280

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 0 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 1 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 2 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 3 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  rowCanonical3

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 5 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 0 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 1 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 2 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 3 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 4 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 5 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 0 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 1 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 2 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 3 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows15280
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows15296

open EN.Certificate.ReplayDegreeRows.Rows15296

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 5 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 0 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 1 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 0 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 3 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  rowCanonical5

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 1 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 1 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 2 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 3 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 4 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 5 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 0 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 1 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows15296
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows15312

open EN.Certificate.ReplayDegreeRows.Rows15312

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 2 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 3 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  rowCanonical1

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 5 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 0 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 1 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 0 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 3 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  rowCanonical7

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 1 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 0 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 1 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 0 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 3 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  rowCanonical13

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 1 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows15312
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows15328

open EN.Certificate.ReplayDegreeRows.Rows15328

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 0 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 1 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 2 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 3 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 4 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 5 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 0 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 1 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 2 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 3 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  rowCanonical9

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 5 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 0 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 1 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 2 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 3 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows15328
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows15344

open EN.Certificate.ReplayDegreeRows.Rows15344

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 4 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 5 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 0 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 1 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 2 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 3 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 4 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 5 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 1 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 2 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 3 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 4 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 5 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 0 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 1 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows15344
end
