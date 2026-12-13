module
public import EN.Certificate.ReplayContributionSupport
public import ENReplay.Batches.Degree.B0012
public import ENReplay.Batches.Degree.B0013
public import ENReplay.Batches.Degree.B0014
public import ENReplay.Batches.Degree.B0015

@[expose] public section

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows00768

open EN.Certificate.ReplayDegreeRows.Rows00768

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 0 row0 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 1 row1 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 2 row2 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 3 row3 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 4 row4 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 3 row5 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 0 row6 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 1 row7 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 1 row8 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 2 row12 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 4 row13 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 0 row14 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 1 row15 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows00768
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows00784

open EN.Certificate.ReplayDegreeRows.Rows00784

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 2 row0 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 4 row2 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 3 row6 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 4 row7 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 1 row9 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 2 row10 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 4 row12 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 1 row13 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 0 row14 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 2 row15 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows00784
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows00800

open EN.Certificate.ReplayDegreeRows.Rows00800

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 2 row3 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 0 row4 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 1 row5 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 2 row6 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 3 row7 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 4 row8 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 1 row11 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 3 row12 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 1 row14 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 1 row15 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows00800
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows00816

open EN.Certificate.ReplayDegreeRows.Rows00816

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 0 row0 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 1 row1 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 2 row2 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 2 row3 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 4 row4 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 0 row6 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 1 row7 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 3 row8 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 0 row12 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 1 row13 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 2 row14 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 3 row15 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows00816
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows00832

open EN.Certificate.ReplayDegreeRows.Rows00832

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 4 row0 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 0 row2 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 1 row7 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 1 row9 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 2 row10 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 4 row12 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 2 row13 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 0 row14 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 1 row15 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows00832
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows00848

open EN.Certificate.ReplayDegreeRows.Rows00848

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 2 row3 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 4 row5 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 2 row6 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 3 row9 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 0 row10 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 1 row11 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 3 row13 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 4 row14 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 0 row15 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows00848
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows00864

open EN.Certificate.ReplayDegreeRows.Rows00864

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 2 row4 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 3 row7 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 1 row9 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 2 row10 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 3 row11 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 4 row12 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 3 row13 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 0 row14 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 1 row15 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows00864
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows00880

open EN.Certificate.ReplayDegreeRows.Rows00880

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 2 row0 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 2 row3 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 4 row5 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 3 row6 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 1 row7 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 0 row10 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 1 row11 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 2 row12 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 3 row13 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 4 row14 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 0 row15 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows00880
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows00896

open EN.Certificate.ReplayDegreeRows.Rows00896

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 1 row1 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 0 row4 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 1 row5 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 3 row7 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 4 row8 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 3 row12 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 4 row13 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 0 row15 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows00896
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows00912

open EN.Certificate.ReplayDegreeRows.Rows00912

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 0 row0 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 0 row2 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 1 row3 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 3 row5 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 4 row6 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 3 row7 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 1 row9 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 2 row10 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 2 row13 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 4 row15 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows00912
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows00928

open EN.Certificate.ReplayDegreeRows.Rows00928

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 2 row3 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 0 row4 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 1 row5 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 2 row6 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 3 row7 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 4 row8 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 3 row9 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 0 row10 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 2 row12 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 1 row14 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 1 row15 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows00928
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows00944

open EN.Certificate.ReplayDegreeRows.Rows00944

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 4 row1 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 2 row4 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 0 row6 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 1 row7 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 2 row8 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 4 row10 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 1 row13 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 0 row15 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows00944
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows00960

open EN.Certificate.ReplayDegreeRows.Rows00960

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 1 row1 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 0 row4 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 1 row5 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 2 row6 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 2 row7 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 4 row8 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 0 row10 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 1 row11 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 3 row12 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 1 row14 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 2 row15 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows00960
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows00976

open EN.Certificate.ReplayDegreeRows.Rows00976

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 4 row1 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 2 row3 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 0 row4 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 0 row6 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 1 row7 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 2 row8 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 4 row10 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 1 row13 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 1 row14 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 4 row15 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows00976
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows00992

open EN.Certificate.ReplayDegreeRows.Rows00992

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 0 row0 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 1 row1 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 3 row3 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 4 row4 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 3 row5 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 0 row6 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 2 row8 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 1 row11 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 3 row12 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 4 row13 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 0 row15 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows00992
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows01008

open EN.Certificate.ReplayDegreeRows.Rows01008

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 1 row1 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 0 row2 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 1 row3 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 2 row4 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 4 row6 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 1 row8 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 2 row10 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 4 row11 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 0 row12 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 1 row13 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 1 row14 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 3 row15 (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows01008
end
