module

meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskMoves.Rows16512
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P026
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P045
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P059
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import ENReplay.Keys.P073
public import ENReplay.Keys.P074
public import ENReplay.Keys.P075
public import ENReplay.Keys.P076

@[expose] public section

/- ENReplay.Batches.Degree.B0258 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows16512

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14314 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-857695) 67108864, degreeTerms% "14314 1;14318 -1;26938 -1;29645 -1;31889 -1;34385 -1;33908 -1;36134 -1;39888 -1;40339 -1;38747 -1;39786 -1;40185 -1;40825 -1;44285 -1;44567 -1;44673 -1;44761 -1;39641 -1;41818 -1;45389 -1;45619 -1;42432 -1;43062 -1;46321 -1;46361 -1;46451 -1;46570 -1;46774 -1;46852 -1;46958 -1;47046 -1;47099 -1;47161 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14318 B16512.0;26938 B16512.1;29645 B16512.2;31889 B16512.3;34385 B16512.4;33908 B16512.5;36134 B16512.6;39888 B16512.7;40339 B16512.8;38747 B16512.9;39786 B16512.10;40185 B16512.11;40825 B16512.12;44285 B16512.13;44567 B16512.14;44673 B16512.15;44761 B16512.16;39641 B16512.17;41818 B16512.18;45389 B16512.19;45619 B16512.20;42432 B16512.21;43062 B16512.22;46321 B16512.23;46361 B16512.24;46451 B16512.25;46570 B16512.26;46774 B16512.27;46852 B16512.28;46958 B16512.29;47046 B16512.30;47099 B16512.31;47161 B16512.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14314 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-851861) 67108864, degreeTerms% "14314 1;14317 -1;26982 -1;29659 -1;31897 -1;34390 -1;33908 -1;36134 -1;39888 -1;40339 -1;38790 -1;39798 -1;40197 -1;40832 -1;44285 -1;44567 -1;44673 -1;44761 -1;39695 -1;41827 -1;45400 -1;45623 -1;42432 -1;43062 -1;46321 -1;46361 -1;46499 -1;46573 -1;46779 -1;46855 -1;46958 -1;47046 -1;47099 -1;47161 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14317 B16512.0;26982 B16512.33;29659 B16512.34;31897 B16512.35;34390 B16512.36;33908 B16512.5;36134 B16512.6;39888 B16512.7;40339 B16512.8;38790 B16512.37;39798 B16512.38;40197 B16512.39;40832 B16512.40;44285 B16512.13;44567 B16512.14;44673 B16512.15;44761 B16512.16;39695 B16512.41;41827 B16512.42;45400 B16512.43;45623 B16512.44;42432 B16512.21;43062 B16512.22;46321 B16512.23;46361 B16512.24;46499 B16512.45;46573 B16512.46;46779 B16512.47;46855 B16512.48;46958 B16512.29;47046 B16512.30;47099 B16512.31;47161 B16512.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14314 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-308805) 33554432, degreeTerms% "14314 1;14316 -1;30785 -1;31616 -1;31983 -1;34586 -1;38747 -1;39786 -1;40185 -1;40825 -1;38790 -1;39798 -1;40197 -1;40832 -1;44285 -1;44567 -1;44673 -1;44761 -1;44349 -1;45713 -1;45880 -1;46036 -1;46451 -1;46570 -1;46774 -1;46852 -1;46499 -1;46573 -1;46779 -1;46855 -1;46958 -1;47046 -1;47099 -1;47161 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14316 B16512.0;30785 B16512.49;31616 B16512.50;31983 B16512.51;34586 B16512.52;38747 B16512.9;39786 B16512.10;40185 B16512.11;40825 B16512.12;38790 B16512.37;39798 B16512.38;40197 B16512.39;40832 B16512.40;44285 B16512.13;44567 B16512.14;44673 B16512.15;44761 B16512.16;44349 B16512.53;45713 B16512.54;45880 B16512.55;46036 B16512.56;46451 B16512.25;46570 B16512.26;46774 B16512.27;46852 B16512.28;46499 B16512.45;46573 B16512.46;46779 B16512.47;46855 B16512.48;46958 B16512.29;47046 B16512.30;47099 B16512.31;47161 B16512.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14314 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1308291) 67108864, degreeTerms% "14314 1;14315 -1;37922 -1;38720 -1;44031 -1;45063 -1;39641 -1;41818 -1;45389 -1;45619 -1;39695 -1;41827 -1;45400 -1;45623 -1;42432 -1;43062 -1;46321 -1;46361 -1;44349 -1;45713 -1;45880 -1;46036 -1;46451 -1;46570 -1;46774 -1;46852 -1;46499 -1;46573 -1;46779 -1;46855 -1;46958 -1;47046 -1;47099 -1;47161 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14315 B16512.0;37922 B16512.57;38720 B16512.58;44031 B16512.59;45063 B16512.60;39641 B16512.17;41818 B16512.18;45389 B16512.19;45619 B16512.20;39695 B16512.41;41827 B16512.42;45400 B16512.43;45623 B16512.44;42432 B16512.21;43062 B16512.22;46321 B16512.23;46361 B16512.24;44349 B16512.53;45713 B16512.54;45880 B16512.55;46036 B16512.56;46451 B16512.25;46570 B16512.26;46774 B16512.27;46852 B16512.28;46499 B16512.45;46573 B16512.46;46779 B16512.47;46855 B16512.48;46958 B16512.29;47046 B16512.30;47099 B16512.31;47161 B16512.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14321 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-806213) 33554432, degreeTerms% "14321 1;14326 -1;23168 -1;24097 -1;29649 -2;34387 -2;36136 -1;40340 -1;31617 -1;34587 -1;39789 -2;40827 -2;44569 -1;44762 -1;38721 -1;45064 -1;41820 -2;45620 -2;43063 -1;46362 -1;45714 -1;46037 -1;46572 -2;46854 -2;47047 -1;47162 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14326 B16512.0;23168 B16512.61;24097 B16512.62;29649 B16512.2;34387 B16512.4;29649 B16512.34;34387 B16512.36;36136 B16512.6;40340 B16512.8;31617 B16512.50;34587 B16512.52;39789 B16512.10;40827 B16512.12;39789 B16512.38;40827 B16512.40;44569 B16512.14;44762 B16512.16;38721 B16512.58;45064 B16512.60;41820 B16512.18;45620 B16512.20;41820 B16512.42;45620 B16512.44;43063 B16512.22;46362 B16512.24;45714 B16512.54;46037 B16512.56;46572 B16512.26;46854 B16512.28;46572 B16512.46;46854 B16512.48;47047 B16512.30;47162 B16512.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14321 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-203699) 16777216, degreeTerms% "14321 1;14325 -1;23420 -1;24097 -1;31893 -2;34387 -2;39890 -1;40340 -1;31984 -1;34587 -1;40188 -2;40827 -2;44675 -1;44762 -1;44032 -1;45064 -1;45392 -2;45620 -2;46322 -1;46362 -1;45881 -1;46037 -1;46776 -2;46854 -2;47100 -1;47162 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14325 B16512.0;23420 B16512.63;24097 B16512.62;31893 B16512.3;34387 B16512.4;31893 B16512.64;34387 B16512.36;39890 B16512.7;40340 B16512.8;31984 B16512.51;34587 B16512.52;40188 B16512.11;40827 B16512.12;40188 B16512.39;40827 B16512.40;44675 B16512.15;44762 B16512.16;44032 B16512.59;45064 B16512.60;45392 B16512.19;45620 B16512.20;45392 B16512.65;45620 B16512.44;46322 B16512.23;46362 B16512.24;45881 B16512.55;46037 B16512.56;46776 B16512.27;46854 B16512.28;46776 B16512.47;46854 B16512.48;47100 B16512.31;47162 B16512.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14321 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1134547) 67108864, degreeTerms% "14321 1;14324 -1;26946 -1;29649 -1;31893 -1;34387 -1;33910 -1;36136 -1;39890 -1;40340 -1;38753 -1;39789 -1;40188 -1;40827 -1;44287 -1;44569 -1;44675 -1;44762 -1;39650 -1;41820 -1;45392 -1;45620 -1;42433 -1;43063 -1;46322 -1;46362 -1;46457 -1;46572 -1;46776 -1;46854 -1;46959 -1;47047 -1;47100 -1;47162 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14324 B16512.66;26946 B16512.1;29649 B16512.2;31893 B16512.3;34387 B16512.4;33910 B16512.5;36136 B16512.6;39890 B16512.7;40340 B16512.8;38753 B16512.9;39789 B16512.10;40188 B16512.11;40827 B16512.12;44287 B16512.13;44569 B16512.14;44675 B16512.15;44762 B16512.16;39650 B16512.17;41820 B16512.18;45392 B16512.19;45620 B16512.20;42433 B16512.21;43063 B16512.22;46322 B16512.23;46362 B16512.24;46457 B16512.25;46572 B16512.26;46776 B16512.27;46854 B16512.28;46959 B16512.29;47047 B16512.30;47100 B16512.31;47162 B16512.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1134547) 67108864, degreeTerms% "14321 1;14324 -1;26946 -1;29649 -1;31893 -1;34387 -1;33910 -1;36136 -1;39890 -1;40340 -1;38753 -1;39789 -1;40188 -1;40827 -1;44287 -1;44569 -1;44675 -1;44762 -1;39650 -1;41820 -1;45392 -1;45620 -1;42433 -1;43063 -1;46322 -1;46362 -1;46457 -1;46572 -1;46776 -1;46854 -1;46959 -1;47047 -1;47100 -1;47162 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14321 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1081939) 67108864, degreeTerms% "14321 1;14323 -1;30786 -1;31617 -1;31984 -1;34587 -1;38753 -2;39789 -2;40188 -2;40827 -2;44287 -1;44569 -1;44675 -1;44762 -1;44350 -1;45714 -1;45881 -1;46037 -1;46457 -2;46572 -2;46776 -2;46854 -2;46959 -1;47047 -1;47100 -1;47162 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14323 B16512.0;30786 B16512.49;31617 B16512.50;31984 B16512.51;34587 B16512.52;38753 B16512.9;39789 B16512.10;40188 B16512.11;40827 B16512.12;38753 B16512.37;39789 B16512.38;40188 B16512.39;40827 B16512.40;44287 B16512.13;44569 B16512.14;44675 B16512.15;44762 B16512.16;44350 B16512.53;45714 B16512.54;45881 B16512.55;46037 B16512.56;46457 B16512.25;46572 B16512.26;46776 B16512.27;46854 B16512.28;46457 B16512.45;46572 B16512.46;46776 B16512.47;46854 B16512.48;46959 B16512.29;47047 B16512.30;47100 B16512.31;47162 B16512.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14321 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-397311) 33554432, degreeTerms% "14321 1;14322 -1;37923 -1;38721 -1;44032 -1;45064 -1;39650 -2;41820 -2;45392 -2;45620 -2;42433 -1;43063 -1;46322 -1;46362 -1;44350 -1;45714 -1;45881 -1;46037 -1;46457 -2;46572 -2;46776 -2;46854 -2;46959 -1;47047 -1;47100 -1;47162 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14322 B16512.0;37923 B16512.57;38721 B16512.58;44032 B16512.59;45064 B16512.60;39650 B16512.17;41820 B16512.18;45392 B16512.19;45620 B16512.20;39650 B16512.41;41820 B16512.42;45392 B16512.65;45620 B16512.44;42433 B16512.21;43063 B16512.22;46322 B16512.23;46362 B16512.24;44350 B16512.53;45714 B16512.54;45881 B16512.55;46037 B16512.56;46457 B16512.25;46572 B16512.26;46776 B16512.27;46854 B16512.28;46457 B16512.45;46572 B16512.46;46776 B16512.47;46854 B16512.48;46959 B16512.29;47047 B16512.30;47100 B16512.31;47162 B16512.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14327 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-618263) 33554432, degreeTerms% "14327 1;14332 -1;23421 -1;24098 -1;31929 -1;34593 -1;31939 -2;34604 -2;40200 -2;40834 -2;40214 -1;40845 -1;44679 -1;44763 -1;44057 -1;45073 -1;45812 -1;46102 -1;45860 -2;46112 -2;46895 -2;47060 -2;46909 -1;47074 -1;47169 -1;47215 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14332 B16512.67;23421 B16512.68;24098 B16512.69;31929 B16512.70;34593 B16512.71;31939 B16512.72;34604 B16512.73;40200 B16512.74;40834 B16512.75;31939 B16512.76;34604 B16512.77;40200 B16512.78;40834 B16512.79;40214 B16512.80;40845 B16512.81;44679 B16512.82;44763 B16512.83;44057 B16512.84;45073 B16512.85;45812 B16512.86;46102 B16512.87;45860 B16512.88;46112 B16512.89;46895 B16512.90;47060 B16512.91;45860 B16512.92;46112 B16512.93;46895 B16512.94;47060 B16512.95;46909 B16512.96;47074 B16512.97;47169 B16512.98;47215 B16512.99"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14327 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1359467) 67108864, degreeTerms% "14327 1;14331 -1;23439 -1;24098 -1;31966 -1;34593 -1;31983 -2;34604 -2;40238 -2;40834 -2;40247 -1;40845 -1;44701 -1;44763 -1;44078 -1;45073 -1;45823 -1;46102 -1;45880 -2;46112 -2;46926 -2;47060 -2;46936 -1;47074 -1;47185 -1;47215 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14331 B16512.67;23439 B16512.100;24098 B16512.69;31966 B16512.101;34593 B16512.71;31983 B16512.102;34604 B16512.73;40238 B16512.103;40834 B16512.75;31983 B16512.104;34604 B16512.77;40238 B16512.105;40834 B16512.79;40247 B16512.106;40845 B16512.81;44701 B16512.107;44763 B16512.83;44078 B16512.108;45073 B16512.85;45823 B16512.109;46102 B16512.87;45880 B16512.110;46112 B16512.89;46926 B16512.111;47060 B16512.91;45880 B16512.112;46112 B16512.93;46926 B16512.113;47060 B16512.95;46936 B16512.114;47074 B16512.97;47185 B16512.115;47215 B16512.99"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14327 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-755735) 67108864, degreeTerms% "14327 1;14330 -1;30366 -1;31929 -1;31966 -1;34593 -1;37517 -2;40200 -2;40238 -2;40834 -2;42902 -1;44679 -1;44701 -1;44763 -1;40475 -1;45812 -1;45823 -1;46102 -1;43103 -2;46895 -2;46926 -2;47060 -2;43531 -1;47169 -1;47185 -1;47215 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14330 B16512.67;30366 B16512.116;31929 B16512.70;31966 B16512.101;34593 B16512.71;37517 B16512.117;40200 B16512.74;40238 B16512.103;40834 B16512.75;37517 B16512.118;40200 B16512.78;40238 B16512.105;40834 B16512.79;42902 B16512.119;44679 B16512.82;44701 B16512.107;44763 B16512.83;40475 B16512.120;45812 B16512.86;45823 B16512.109;46102 B16512.87;43103 B16512.121;46895 B16512.90;46926 B16512.111;47060 B16512.91;43103 B16512.122;46895 B16512.94;46926 B16512.113;47060 B16512.95;43531 B16512.123;47169 B16512.98;47185 B16512.115;47215 B16512.99"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14327 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-302491) 33554432, degreeTerms% "14327 1;14329 -1;30386 -1;31939 -1;31983 -1;34604 -1;37517 -1;40200 -1;40238 -1;40834 -1;37539 -1;40214 -1;40247 -1;40845 -1;42902 -1;44679 -1;44701 -1;44763 -1;40500 -1;45860 -1;45880 -1;46112 -1;43103 -1;46895 -1;46926 -1;47060 -1;43126 -1;46909 -1;46936 -1;47074 -1;43531 -1;47169 -1;47185 -1;47215 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14329 B16512.124;30386 B16512.125;31939 B16512.72;31983 B16512.102;34604 B16512.73;37517 B16512.117;40200 B16512.74;40238 B16512.103;40834 B16512.75;37539 B16512.126;40214 B16512.80;40247 B16512.106;40845 B16512.81;42902 B16512.119;44679 B16512.82;44701 B16512.107;44763 B16512.83;40500 B16512.127;45860 B16512.88;45880 B16512.110;46112 B16512.89;43103 B16512.121;46895 B16512.90;46926 B16512.111;47060 B16512.91;43126 B16512.128;46909 B16512.96;46936 B16512.114;47074 B16512.97;43531 B16512.123;47169 B16512.98;47185 B16512.115;47215 B16512.99"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-302491) 33554432, degreeTerms% "14327 1;14329 -1;30386 -1;31939 -1;31983 -1;34604 -1;37517 -1;40200 -1;40238 -1;40834 -1;37539 -1;40214 -1;40247 -1;40845 -1;42902 -1;44679 -1;44701 -1;44763 -1;40500 -1;45860 -1;45880 -1;46112 -1;43103 -1;46895 -1;46926 -1;47060 -1;43126 -1;46909 -1;46936 -1;47074 -1;43531 -1;47169 -1;47185 -1;47215 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14327 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-56023) 33554432, degreeTerms% "14327 1;14328 -1;38023 -1;44057 -1;44078 -1;45073 -1;40475 -1;45812 -1;45823 -1;46102 -1;40500 -2;45860 -2;45880 -2;46112 -2;43103 -2;46895 -2;46926 -2;47060 -2;43126 -1;46909 -1;46936 -1;47074 -1;43531 -1;47169 -1;47185 -1;47215 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14328 B16512.67;38023 B16512.129;44057 B16512.84;44078 B16512.108;45073 B16512.85;40475 B16512.120;45812 B16512.86;45823 B16512.109;46102 B16512.87;40500 B16512.127;45860 B16512.88;45880 B16512.110;46112 B16512.89;43103 B16512.121;46895 B16512.90;46926 B16512.111;47060 B16512.91;40500 B16512.130;45860 B16512.92;45880 B16512.112;46112 B16512.93;43103 B16512.122;46895 B16512.94;46926 B16512.113;47060 B16512.95;43126 B16512.128;46909 B16512.96;46936 B16512.114;47074 B16512.97;43531 B16512.123;47169 B16512.98;47185 B16512.115;47215 B16512.99"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows16512
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16528

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14333 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1192781) 67108864, degreeTerms% "14333 1;14338 -1;23422 -1;24099 -1;31930 -2;34594 -2;40201 -1;40835 -1;31940 -1;34605 -1;40202 -2;40836 -2;44680 -1;44764 -1;44058 -1;45074 -1;45817 -2;46103 -2;46896 -1;47061 -1;45861 -1;46113 -1;46897 -2;47062 -2;47170 -1;47216 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14338 B16512.67;23422 B16512.68;24099 B16512.69;31930 B16512.70;34594 B16512.71;31930 B16512.72;34594 B16512.73;40201 B16512.74;40835 B16512.75;31940 B16512.76;34605 B16512.77;40202 B16512.78;40836 B16512.79;40202 B16512.80;40836 B16512.81;44680 B16512.82;44764 B16512.83;44058 B16512.84;45074 B16512.85;45817 B16512.86;46103 B16512.87;45817 B16512.88;46103 B16512.89;46896 B16512.90;47061 B16512.91;45861 B16512.92;46113 B16512.93;46897 B16512.94;47062 B16512.95;46897 B16512.96;47062 B16512.97;47170 B16512.98;47216 B16512.99"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14333 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-674643) 67108864, degreeTerms% "14333 1;14337 -1;23440 -1;24099 -1;31969 -2;34594 -2;40239 -1;40835 -1;31984 -1;34605 -1;40240 -2;40836 -2;44702 -1;44764 -1;44079 -1;45074 -1;45831 -2;46103 -2;46927 -1;47061 -1;45881 -1;46113 -1;46928 -2;47062 -2;47186 -1;47216 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14337 B16512.67;23440 B16512.100;24099 B16512.69;31969 B16512.101;34594 B16512.71;31969 B16512.102;34594 B16512.73;40239 B16512.103;40835 B16512.75;31984 B16512.104;34605 B16512.77;40240 B16512.105;40836 B16512.79;40240 B16512.106;40836 B16512.81;44702 B16512.107;44764 B16512.83;44079 B16512.108;45074 B16512.85;45831 B16512.109;46103 B16512.87;45831 B16512.110;46103 B16512.89;46927 B16512.111;47061 B16512.91;45881 B16512.112;46113 B16512.93;46928 B16512.113;47062 B16512.95;46928 B16512.114;47062 B16512.97;47186 B16512.115;47216 B16512.99"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14333 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-589601) 67108864, degreeTerms% "14333 1;14336 -1;30370 -1;31930 -1;31969 -1;34594 -1;37521 -1;40201 -1;40239 -1;40835 -1;37525 -1;40202 -1;40240 -1;40836 -1;42905 -1;44680 -1;44702 -1;44764 -1;40482 -1;45817 -1;45831 -1;46103 -1;43106 -1;46896 -1;46927 -1;47061 -1;43112 -1;46897 -1;46928 -1;47062 -1;43533 -1;47170 -1;47186 -1;47216 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14336 B16512.131;30370 B16512.116;31930 B16512.70;31969 B16512.101;34594 B16512.71;37521 B16512.117;40201 B16512.74;40239 B16512.103;40835 B16512.75;37525 B16512.118;40202 B16512.78;40240 B16512.105;40836 B16512.79;42905 B16512.119;44680 B16512.82;44702 B16512.107;44764 B16512.83;40482 B16512.120;45817 B16512.86;45831 B16512.109;46103 B16512.87;43106 B16512.121;46896 B16512.90;46927 B16512.111;47061 B16512.91;43112 B16512.122;46897 B16512.94;46928 B16512.113;47062 B16512.95;43533 B16512.123;47170 B16512.98;47186 B16512.115;47216 B16512.99"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-589601) 67108864, degreeTerms% "14333 1;14336 -1;30370 -1;31930 -1;31969 -1;34594 -1;37521 -1;40201 -1;40239 -1;40835 -1;37525 -1;40202 -1;40240 -1;40836 -1;42905 -1;44680 -1;44702 -1;44764 -1;40482 -1;45817 -1;45831 -1;46103 -1;43106 -1;46896 -1;46927 -1;47061 -1;43112 -1;46897 -1;46928 -1;47062 -1;43533 -1;47170 -1;47186 -1;47216 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14333 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-797959) 67108864, degreeTerms% "14333 1;14335 -1;30387 -1;31940 -1;31984 -1;34605 -1;37525 -2;40202 -2;40240 -2;40836 -2;42905 -1;44680 -1;44702 -1;44764 -1;40502 -1;45861 -1;45881 -1;46113 -1;43112 -2;46897 -2;46928 -2;47062 -2;43533 -1;47170 -1;47186 -1;47216 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14335 B16512.67;30387 B16512.132;31940 B16512.76;31984 B16512.104;34605 B16512.77;37525 B16512.118;40202 B16512.78;40240 B16512.105;40836 B16512.79;37525 B16512.126;40202 B16512.80;40240 B16512.106;40836 B16512.81;42905 B16512.119;44680 B16512.82;44702 B16512.107;44764 B16512.83;40502 B16512.130;45861 B16512.92;45881 B16512.112;46113 B16512.93;43112 B16512.122;46897 B16512.94;46928 B16512.113;47062 B16512.95;43112 B16512.128;46897 B16512.96;46928 B16512.114;47062 B16512.97;43533 B16512.123;47170 B16512.98;47186 B16512.115;47216 B16512.99"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14333 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-424169) 33554432, degreeTerms% "14333 1;14334 -1;38025 -1;44058 -1;44079 -1;45074 -1;40482 -2;45817 -2;45831 -2;46103 -2;43106 -1;46896 -1;46927 -1;47061 -1;40502 -1;45861 -1;45881 -1;46113 -1;43112 -2;46897 -2;46928 -2;47062 -2;43533 -1;47170 -1;47186 -1;47216 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14334 B16512.67;38025 B16512.129;44058 B16512.84;44079 B16512.108;45074 B16512.85;40482 B16512.120;45817 B16512.86;45831 B16512.109;46103 B16512.87;40482 B16512.127;45817 B16512.88;45831 B16512.110;46103 B16512.89;43106 B16512.121;46896 B16512.90;46927 B16512.111;47061 B16512.91;40502 B16512.130;45861 B16512.92;45881 B16512.112;46113 B16512.93;43112 B16512.122;46897 B16512.94;46928 B16512.113;47062 B16512.95;43112 B16512.128;46897 B16512.96;46928 B16512.114;47062 B16512.97;43533 B16512.123;47170 B16512.98;47186 B16512.115;47216 B16512.99"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14339 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1058475) 33554432, degreeTerms% "14339 1;14344 -1;23423 -1;24100 -1;31931 -1;34596 -1;31941 -2;34607 -2;40204 -2;40837 -2;40216 -1;40847 -1;44682 -1;44765 -1;44051 -1;45066 -1;45816 -1;46104 -1;45854 -2;46114 -2;46898 -2;47063 -2;46910 -1;47075 -1;47171 -1;47217 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14344 B16512.67;23423 B16512.68;24100 B16512.69;31931 B16512.70;34596 B16512.71;31941 B16512.72;34607 B16512.73;40204 B16512.74;40837 B16512.75;31941 B16512.76;34607 B16512.77;40204 B16512.78;40837 B16512.79;40216 B16512.80;40847 B16512.81;44682 B16512.82;44765 B16512.83;44051 B16512.84;45066 B16512.85;45816 B16512.86;46104 B16512.87;45854 B16512.88;46114 B16512.89;46898 B16512.90;47063 B16512.91;45854 B16512.92;46114 B16512.93;46898 B16512.94;47063 B16512.95;46910 B16512.96;47075 B16512.97;47171 B16512.98;47217 B16512.99"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14339 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-676253) 67108864, degreeTerms% "14339 1;14343 -1;23441 -1;24100 -1;31970 -1;34596 -1;31985 -2;34607 -2;40241 -2;40837 -2;40248 -1;40847 -1;44703 -1;44765 -1;44073 -1;45066 -1;45829 -1;46104 -1;45875 -2;46114 -2;46929 -2;47063 -2;46937 -1;47075 -1;47187 -1;47217 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14343 B16512.67;23441 B16512.100;24100 B16512.69;31970 B16512.101;34596 B16512.71;31985 B16512.102;34607 B16512.73;40241 B16512.103;40837 B16512.75;31985 B16512.104;34607 B16512.77;40241 B16512.105;40837 B16512.79;40248 B16512.106;40847 B16512.81;44703 B16512.107;44765 B16512.83;44073 B16512.108;45066 B16512.85;45829 B16512.109;46104 B16512.87;45875 B16512.110;46114 B16512.89;46929 B16512.111;47063 B16512.91;45875 B16512.112;46114 B16512.93;46929 B16512.113;47063 B16512.95;46937 B16512.114;47075 B16512.97;47187 B16512.115;47217 B16512.99"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14339 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-105371) 8388608, degreeTerms% "14339 1;14342 -1;30371 -1;31931 -1;31970 -1;34596 -1;37526 -2;40204 -2;40241 -2;40837 -2;42908 -1;44682 -1;44703 -1;44765 -1;40478 -1;45816 -1;45829 -1;46104 -1;43109 -2;46898 -2;46929 -2;47063 -2;43535 -1;47171 -1;47187 -1;47217 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14342 B16512.67;30371 B16512.116;31931 B16512.70;31970 B16512.101;34596 B16512.71;37526 B16512.117;40204 B16512.74;40241 B16512.103;40837 B16512.75;37526 B16512.118;40204 B16512.78;40241 B16512.105;40837 B16512.79;42908 B16512.119;44682 B16512.82;44703 B16512.107;44765 B16512.83;40478 B16512.120;45816 B16512.86;45829 B16512.109;46104 B16512.87;43109 B16512.121;46898 B16512.90;46929 B16512.111;47063 B16512.91;43109 B16512.122;46898 B16512.94;46929 B16512.113;47063 B16512.95;43535 B16512.123;47171 B16512.98;47187 B16512.115;47217 B16512.99"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14339 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-439391) 33554432, degreeTerms% "14339 1;14341 -1;30388 -1;31941 -1;31985 -1;34607 -1;37526 -1;40204 -1;40241 -1;40837 -1;37540 -1;40216 -1;40248 -1;40847 -1;42908 -1;44682 -1;44703 -1;44765 -1;40493 -1;45854 -1;45875 -1;46114 -1;43109 -1;46898 -1;46929 -1;47063 -1;43122 -1;46910 -1;46937 -1;47075 -1;43535 -1;47171 -1;47187 -1;47217 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14341 B16512.124;30388 B16512.125;31941 B16512.72;31985 B16512.102;34607 B16512.73;37526 B16512.117;40204 B16512.74;40241 B16512.103;40837 B16512.75;37540 B16512.126;40216 B16512.80;40248 B16512.106;40847 B16512.81;42908 B16512.119;44682 B16512.82;44703 B16512.107;44765 B16512.83;40493 B16512.127;45854 B16512.88;45875 B16512.110;46114 B16512.89;43109 B16512.121;46898 B16512.90;46929 B16512.111;47063 B16512.91;43122 B16512.128;46910 B16512.96;46937 B16512.114;47075 B16512.97;43535 B16512.123;47171 B16512.98;47187 B16512.115;47217 B16512.99"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-439391) 33554432, degreeTerms% "14339 1;14341 -1;30388 -1;31941 -1;31985 -1;34607 -1;37526 -1;40204 -1;40241 -1;40837 -1;37540 -1;40216 -1;40248 -1;40847 -1;42908 -1;44682 -1;44703 -1;44765 -1;40493 -1;45854 -1;45875 -1;46114 -1;43109 -1;46898 -1;46929 -1;47063 -1;43122 -1;46910 -1;46937 -1;47075 -1;43535 -1;47171 -1;47187 -1;47217 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14339 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-444883) 33554432, degreeTerms% "14339 1;14340 -1;38014 -1;44051 -1;44073 -1;45066 -1;40478 -1;45816 -1;45829 -1;46104 -1;40493 -2;45854 -2;45875 -2;46114 -2;43109 -2;46898 -2;46929 -2;47063 -2;43122 -1;46910 -1;46937 -1;47075 -1;43535 -1;47171 -1;47187 -1;47217 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14340 B16512.67;38014 B16512.129;44051 B16512.84;44073 B16512.108;45066 B16512.85;40478 B16512.120;45816 B16512.86;45829 B16512.109;46104 B16512.87;40493 B16512.127;45854 B16512.88;45875 B16512.110;46114 B16512.89;43109 B16512.121;46898 B16512.90;46929 B16512.111;47063 B16512.91;40493 B16512.130;45854 B16512.92;45875 B16512.112;46114 B16512.93;43109 B16512.122;46898 B16512.94;46929 B16512.113;47063 B16512.95;43122 B16512.128;46910 B16512.96;46937 B16512.114;47075 B16512.97;43535 B16512.123;47171 B16512.98;47187 B16512.115;47217 B16512.99"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14345 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (10811) 67108864, degreeTerms% "14345 1;14349 -1;23425 -1;24101 -1;31933 -1;34597 -1;31947 -2;34608 -2;40205 -2;40838 -2;40218 -1;40848 -1;44683 -1;44766 -1;44062 -1;45075 -1;45813 -1;46105 -1;45865 -2;46115 -2;46899 -2;47064 -2;46912 -1;47076 -1;47175 -1;47218 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14349 B16512.133;23425 B16512.68;24101 B16512.69;31933 B16512.70;34597 B16512.71;31947 B16512.72;34608 B16512.73;40205 B16512.74;40838 B16512.75;31947 B16512.76;34608 B16512.77;40205 B16512.78;40838 B16512.79;40218 B16512.80;40848 B16512.81;44683 B16512.82;44766 B16512.83;44062 B16512.84;45075 B16512.85;45813 B16512.86;46105 B16512.87;45865 B16512.88;46115 B16512.89;46899 B16512.90;47064 B16512.91;45865 B16512.92;46115 B16512.93;46899 B16512.94;47064 B16512.95;46912 B16512.96;47076 B16512.97;47175 B16512.98;47218 B16512.99"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (10811) 67108864, degreeTerms% "14345 1;14349 -1;23425 -1;24101 -1;31933 -1;34597 -1;31947 -2;34608 -2;40205 -2;40838 -2;40218 -1;40848 -1;44683 -1;44766 -1;44062 -1;45075 -1;45813 -1;46105 -1;45865 -2;46115 -2;46899 -2;47064 -2;46912 -1;47076 -1;47175 -1;47218 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14345 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-120787) 4194304, degreeTerms% "14345 1;14348 -1;30367 -1;31933 -2;34597 -1;37518 -2;40205 -4;40838 -2;42903 -1;44683 -2;44766 -1;40476 -1;45813 -2;46105 -1;43104 -2;46899 -4;47064 -2;43532 -1;47175 -2;47218 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14348 B16512.67;30367 B16512.116;31933 B16512.70;31933 B16512.101;34597 B16512.71;37518 B16512.117;40205 B16512.74;40205 B16512.103;40838 B16512.75;37518 B16512.118;40205 B16512.78;40205 B16512.105;40838 B16512.79;42903 B16512.119;44683 B16512.82;44683 B16512.107;44766 B16512.83;40476 B16512.120;45813 B16512.86;45813 B16512.109;46105 B16512.87;43104 B16512.121;46899 B16512.90;46899 B16512.111;47064 B16512.91;43104 B16512.122;46899 B16512.94;46899 B16512.113;47064 B16512.95;43532 B16512.123;47175 B16512.98;47175 B16512.115;47218 B16512.99"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14345 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-183671) 67108864, degreeTerms% "14345 1;14347 -1;30389 -1;31947 -2;34608 -1;37518 -1;40205 -2;40838 -1;37541 -1;40218 -2;40848 -1;42903 -1;44683 -2;44766 -1;40501 -1;45865 -2;46115 -1;43104 -1;46899 -2;47064 -1;43127 -1;46912 -2;47076 -1;43532 -1;47175 -2;47218 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14347 B16512.124;30389 B16512.125;31947 B16512.72;31947 B16512.102;34608 B16512.73;37518 B16512.117;40205 B16512.74;40205 B16512.103;40838 B16512.75;37541 B16512.126;40218 B16512.80;40218 B16512.106;40848 B16512.81;42903 B16512.119;44683 B16512.82;44683 B16512.107;44766 B16512.83;40501 B16512.127;45865 B16512.88;45865 B16512.110;46115 B16512.89;43104 B16512.121;46899 B16512.90;46899 B16512.111;47064 B16512.91;43127 B16512.128;46912 B16512.96;46912 B16512.114;47076 B16512.97;43532 B16512.123;47175 B16512.98;47175 B16512.115;47218 B16512.99"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows16528
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16544

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14345 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-183671) 67108864, degreeTerms% "14345 1;14347 -1;30389 -1;31947 -2;34608 -1;37518 -1;40205 -2;40838 -1;37541 -1;40218 -2;40848 -1;42903 -1;44683 -2;44766 -1;40501 -1;45865 -2;46115 -1;43104 -1;46899 -2;47064 -1;43127 -1;46912 -2;47076 -1;43532 -1;47175 -2;47218 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14347 B16512.124;30389 B16512.125;31947 B16512.72;31947 B16512.102;34608 B16512.73;37518 B16512.117;40205 B16512.74;40205 B16512.103;40838 B16512.75;37541 B16512.126;40218 B16512.80;40218 B16512.106;40848 B16512.81;42903 B16512.119;44683 B16512.82;44683 B16512.107;44766 B16512.83;40501 B16512.127;45865 B16512.88;45865 B16512.110;46115 B16512.89;43104 B16512.121;46899 B16512.90;46899 B16512.111;47064 B16512.91;43127 B16512.128;46912 B16512.96;46912 B16512.114;47076 B16512.97;43532 B16512.123;47175 B16512.98;47175 B16512.115;47218 B16512.99"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14345 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-593537) 16777216, degreeTerms% "14345 1;14346 -1;38024 -1;44062 -2;45075 -1;40476 -1;45813 -2;46105 -1;40501 -2;45865 -4;46115 -2;43104 -2;46899 -4;47064 -2;43127 -1;46912 -2;47076 -1;43532 -1;47175 -2;47218 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14346 B16512.67;38024 B16512.129;44062 B16512.84;44062 B16512.108;45075 B16512.85;40476 B16512.120;45813 B16512.86;45813 B16512.109;46105 B16512.87;40501 B16512.127;45865 B16512.88;45865 B16512.110;46115 B16512.89;43104 B16512.121;46899 B16512.90;46899 B16512.111;47064 B16512.91;40501 B16512.130;45865 B16512.92;45865 B16512.112;46115 B16512.93;43104 B16512.122;46899 B16512.94;46899 B16512.113;47064 B16512.95;43127 B16512.128;46912 B16512.96;46912 B16512.114;47076 B16512.97;43532 B16512.123;47175 B16512.98;47175 B16512.115;47218 B16512.99"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14350 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-115403) 16777216, degreeTerms% "14350 1;14354 -1;23426 -1;24102 -1;31936 -1;34598 -2;31943 -1;40206 -1;40839 -1;31948 -1;34609 -1;40207 -1;40840 -2;40217 -1;44684 -1;44767 -1;44063 -1;45076 -1;45821 -1;46106 -2;45827 -1;46900 -1;47065 -1;45866 -1;46116 -1;46901 -1;47066 -2;46911 -1;47176 -1;47219 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14354 B16512.134;23426 B16512.68;24102 B16512.69;31936 B16512.70;34598 B16512.71;31943 B16512.72;34598 B16512.135;40206 B16512.74;40839 B16512.75;31948 B16512.76;34609 B16512.77;40207 B16512.78;40840 B16512.79;40217 B16512.80;40840 B16512.136;44684 B16512.82;44767 B16512.83;44063 B16512.84;45076 B16512.85;45821 B16512.86;46106 B16512.87;45827 B16512.88;46106 B16512.137;46900 B16512.90;47065 B16512.91;45866 B16512.92;46116 B16512.93;46901 B16512.94;47066 B16512.95;46911 B16512.96;47066 B16512.138;47176 B16512.98;47219 B16512.99"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14350 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-115403) 16777216, degreeTerms% "14350 1;14354 -1;23426 -1;24102 -1;31943 -1;34598 -2;31936 -1;40206 -1;40839 -1;31948 -1;34609 -1;40217 -1;40840 -2;40207 -1;44684 -1;44767 -1;44063 -1;45076 -1;45827 -1;46106 -2;45821 -1;46900 -1;47065 -1;45866 -1;46116 -1;46911 -1;47066 -2;46901 -1;47176 -1;47219 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14354 B16512.134;23426 B16512.68;24102 B16512.69;31936 B16512.70;34598 B16512.71;31943 B16512.72;34598 B16512.135;40206 B16512.74;40839 B16512.75;31948 B16512.76;34609 B16512.77;40207 B16512.78;40840 B16512.79;40217 B16512.80;40840 B16512.136;44684 B16512.82;44767 B16512.83;44063 B16512.84;45076 B16512.85;45821 B16512.86;46106 B16512.87;45827 B16512.88;46106 B16512.137;46900 B16512.90;47065 B16512.91;45866 B16512.92;46116 B16512.93;46901 B16512.94;47066 B16512.95;46911 B16512.96;47066 B16512.138;47176 B16512.98;47219 B16512.99"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14350 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-182419) 33554432, degreeTerms% "14350 1;14353 -1;30372 -1;31936 -1;31943 -1;34598 -1;37522 -1;40206 -2;40839 -1;37527 -1;40207 -1;40217 -1;40840 -1;42906 -1;44684 -2;44767 -1;40483 -1;45821 -1;45827 -1;46106 -1;43107 -1;46900 -2;47065 -1;43113 -1;46901 -1;46911 -1;47066 -1;43534 -1;47176 -2;47219 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14353 B16512.134;30372 B16512.116;31936 B16512.70;31943 B16512.101;34598 B16512.71;37522 B16512.117;40206 B16512.74;40206 B16512.139;40839 B16512.75;37527 B16512.118;40207 B16512.78;40217 B16512.105;40840 B16512.79;42906 B16512.119;44684 B16512.82;44684 B16512.140;44767 B16512.83;40483 B16512.120;45821 B16512.86;45827 B16512.109;46106 B16512.87;43107 B16512.121;46900 B16512.90;46900 B16512.141;47065 B16512.91;43113 B16512.122;46901 B16512.94;46911 B16512.113;47066 B16512.95;43534 B16512.123;47176 B16512.98;47176 B16512.142;47219 B16512.99"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14350 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-182419) 33554432, degreeTerms% "14350 1;14353 -1;30372 -1;31943 -1;31936 -1;34598 -1;37522 -1;40206 -2;40839 -1;37527 -1;40217 -1;40207 -1;40840 -1;42906 -1;44684 -2;44767 -1;40483 -1;45827 -1;45821 -1;46106 -1;43107 -1;46900 -2;47065 -1;43113 -1;46911 -1;46901 -1;47066 -1;43534 -1;47176 -2;47219 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14353 B16512.134;30372 B16512.116;31936 B16512.70;31943 B16512.101;34598 B16512.71;37522 B16512.117;40206 B16512.74;40206 B16512.139;40839 B16512.75;37527 B16512.118;40207 B16512.78;40217 B16512.105;40840 B16512.79;42906 B16512.119;44684 B16512.82;44684 B16512.140;44767 B16512.83;40483 B16512.120;45821 B16512.86;45827 B16512.109;46106 B16512.87;43107 B16512.121;46900 B16512.90;46900 B16512.141;47065 B16512.91;43113 B16512.122;46901 B16512.94;46911 B16512.113;47066 B16512.95;43534 B16512.123;47176 B16512.98;47176 B16512.142;47219 B16512.99"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14350 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1290153) 67108864, degreeTerms% "14350 1;14352 -1;30390 -1;31948 -2;34609 -1;37527 -2;40207 -2;40217 -2;40840 -2;42906 -1;44684 -2;44767 -1;40503 -1;45866 -2;46116 -1;43113 -2;46901 -2;46911 -2;47066 -2;43534 -1;47176 -2;47219 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14352 B16512.67;30390 B16512.132;31948 B16512.76;31948 B16512.143;34609 B16512.77;37527 B16512.118;40207 B16512.78;40217 B16512.105;40840 B16512.79;37527 B16512.144;40217 B16512.80;40207 B16512.106;40840 B16512.136;42906 B16512.119;44684 B16512.82;44684 B16512.140;44767 B16512.83;40503 B16512.130;45866 B16512.92;45866 B16512.145;46116 B16512.93;43113 B16512.122;46901 B16512.94;46911 B16512.113;47066 B16512.95;43113 B16512.146;46911 B16512.96;46901 B16512.114;47066 B16512.138;43534 B16512.123;47176 B16512.98;47176 B16512.142;47219 B16512.99"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14350 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-55295) 2097152, degreeTerms% "14350 1;14351 -1;38026 -1;44063 -2;45076 -1;40483 -2;45821 -2;45827 -2;46106 -2;43107 -1;46900 -2;47065 -1;40503 -1;45866 -2;46116 -1;43113 -2;46901 -2;46911 -2;47066 -2;43534 -1;47176 -2;47219 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14351 B16512.67;38026 B16512.129;44063 B16512.84;44063 B16512.147;45076 B16512.85;40483 B16512.120;45821 B16512.86;45827 B16512.109;46106 B16512.87;40483 B16512.148;45827 B16512.88;45821 B16512.110;46106 B16512.137;43107 B16512.121;46900 B16512.90;46900 B16512.141;47065 B16512.91;40503 B16512.130;45866 B16512.92;45866 B16512.145;46116 B16512.93;43113 B16512.122;46901 B16512.94;46911 B16512.113;47066 B16512.95;43113 B16512.146;46911 B16512.96;46901 B16512.114;47066 B16512.138;43534 B16512.123;47176 B16512.98;47176 B16512.142;47219 B16512.99"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14355 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1552615) 67108864, degreeTerms% "14355 1;14360 -1;23427 -1;24103 -1;31937 -1;34600 -1;31949 -2;34611 -2;40208 -2;40841 -2;40219 -1;40850 -1;44685 -1;44768 -1;44060 -1;45069 -1;45819 -1;46107 -1;45863 -2;46117 -2;46902 -2;47067 -2;46913 -1;47077 -1;47177 -1;47220 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14360 B16512.67;23427 B16512.68;24103 B16512.69;31937 B16512.70;34600 B16512.71;31949 B16512.72;34611 B16512.73;40208 B16512.74;40841 B16512.75;31949 B16512.76;34611 B16512.77;40208 B16512.78;40841 B16512.79;40219 B16512.80;40850 B16512.81;44685 B16512.82;44768 B16512.83;44060 B16512.84;45069 B16512.149;45819 B16512.86;46107 B16512.87;45863 B16512.88;46117 B16512.89;46902 B16512.90;47067 B16512.91;45863 B16512.92;46117 B16512.93;46902 B16512.94;47067 B16512.95;46913 B16512.96;47077 B16512.97;47177 B16512.98;47220 B16512.99"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14355 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1300233) 67108864, degreeTerms% "14355 1;14359 -1;23432 -1;24103 -1;31953 -1;34600 -1;31956 -2;34611 -2;40232 -2;40841 -2;40233 -1;40850 -1;44697 -1;44768 -1;44055 -1;45069 -1;45826 -1;46107 -1;45858 -2;46117 -2;46919 -2;47067 -2;46920 -1;47077 -1;47182 -1;47220 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14359 B16512.67;23432 B16512.100;24103 B16512.69;31953 B16512.101;34600 B16512.71;31956 B16512.102;34611 B16512.73;40232 B16512.103;40841 B16512.75;31956 B16512.104;34611 B16512.77;40232 B16512.105;40841 B16512.79;40233 B16512.106;40850 B16512.81;44697 B16512.107;44768 B16512.83;44055 B16512.108;45069 B16512.149;45826 B16512.109;46107 B16512.87;45858 B16512.110;46117 B16512.89;46919 B16512.111;47067 B16512.91;45858 B16512.112;46117 B16512.93;46919 B16512.113;47067 B16512.95;46920 B16512.114;47077 B16512.97;47182 B16512.115;47220 B16512.99"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14355 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1189801) 67108864, degreeTerms% "14355 1;14358 -1;30373 -1;31937 -1;31953 -1;34600 -1;37528 -2;40208 -2;40232 -2;40841 -2;42909 -1;44685 -1;44697 -1;44768 -1;40479 -1;45819 -1;45826 -1;46107 -1;43110 -2;46902 -2;46919 -2;47067 -2;43536 -1;47177 -1;47182 -1;47220 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14358 B16512.67;30373 B16512.116;31937 B16512.70;31953 B16512.101;34600 B16512.71;37528 B16512.117;40208 B16512.74;40232 B16512.103;40841 B16512.75;37528 B16512.118;40208 B16512.78;40232 B16512.105;40841 B16512.79;42909 B16512.119;44685 B16512.82;44697 B16512.107;44768 B16512.83;40479 B16512.120;45819 B16512.86;45826 B16512.109;46107 B16512.87;43110 B16512.121;46902 B16512.90;46919 B16512.111;47067 B16512.91;43110 B16512.122;46902 B16512.94;46919 B16512.113;47067 B16512.95;43536 B16512.123;47177 B16512.98;47182 B16512.115;47220 B16512.99"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14355 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-92215) 4194304, degreeTerms% "14355 1;14357 -1;30391 -1;31949 -1;31956 -1;34611 -1;37528 -1;40208 -1;40232 -1;40841 -1;37542 -1;40219 -1;40233 -1;40850 -1;42909 -1;44685 -1;44697 -1;44768 -1;40494 -1;45863 -1;45858 -1;46117 -1;43110 -1;46902 -1;46919 -1;47067 -1;43123 -1;46913 -1;46920 -1;47077 -1;43536 -1;47177 -1;47182 -1;47220 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14357 B16512.124;30391 B16512.125;31949 B16512.72;31956 B16512.102;34611 B16512.73;37528 B16512.117;40208 B16512.74;40232 B16512.103;40841 B16512.75;37542 B16512.126;40219 B16512.80;40233 B16512.106;40850 B16512.81;42909 B16512.119;44685 B16512.82;44697 B16512.107;44768 B16512.83;40494 B16512.148;45863 B16512.88;45858 B16512.110;46117 B16512.89;43110 B16512.121;46902 B16512.90;46919 B16512.111;47067 B16512.91;43123 B16512.146;46913 B16512.96;46920 B16512.114;47077 B16512.97;43536 B16512.123;47177 B16512.98;47182 B16512.115;47220 B16512.99"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-92215) 4194304, degreeTerms% "14355 1;14357 -1;30391 -1;31949 -1;31956 -1;34611 -1;37528 -1;40208 -1;40232 -1;40841 -1;37542 -1;40219 -1;40233 -1;40850 -1;42909 -1;44685 -1;44697 -1;44768 -1;40494 -1;45863 -1;45858 -1;46117 -1;43110 -1;46902 -1;46919 -1;47067 -1;43123 -1;46913 -1;46920 -1;47077 -1;43536 -1;47177 -1;47182 -1;47220 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14355 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-859279) 33554432, degreeTerms% "14355 1;14356 -1;38015 -1;44060 -1;44055 -1;45069 -1;40479 -1;45819 -1;45826 -1;46107 -1;40494 -2;45863 -2;45858 -2;46117 -2;43110 -2;46902 -2;46919 -2;47067 -2;43123 -1;46913 -1;46920 -1;47077 -1;43536 -1;47177 -1;47182 -1;47220 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14356 B16512.67;38015 B16512.150;44060 B16512.84;44055 B16512.108;45069 B16512.149;40479 B16512.120;45819 B16512.86;45826 B16512.109;46107 B16512.87;40494 B16512.148;45863 B16512.88;45858 B16512.110;46117 B16512.89;43110 B16512.121;46902 B16512.90;46919 B16512.111;47067 B16512.91;40494 B16512.151;45863 B16512.92;45858 B16512.112;46117 B16512.93;43110 B16512.122;46902 B16512.94;46919 B16512.113;47067 B16512.95;43123 B16512.146;46913 B16512.96;46920 B16512.114;47077 B16512.97;43536 B16512.123;47177 B16512.98;47182 B16512.115;47220 B16512.99"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14361 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-749615) 67108864, degreeTerms% "14361 1;14367 -1;23428 -1;24104 -1;31934 -1;34601 -1;31944 -1;34612 -1;40209 -1;40842 -1;31950 -1;34615 -1;40210 -1;40843 -1;40221 -1;40852 -1;44686 -1;44769 -1;44064 -1;45078 -1;45814 -1;46110 -1;45837 -1;46120 -1;46906 -1;47071 -1;45867 -1;46122 -1;46907 -1;47072 -1;46917 -1;47081 -1;47178 -1;47221 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14367 B16512.67;23428 B16512.68;24104 B16512.69;31934 B16512.70;34601 B16512.71;31944 B16512.72;34612 B16512.73;40209 B16512.74;40842 B16512.75;31950 B16512.76;34615 B16512.77;40210 B16512.78;40843 B16512.79;40221 B16512.80;40852 B16512.81;44686 B16512.82;44769 B16512.83;44064 B16512.84;45078 B16512.85;45814 B16512.86;46110 B16512.87;45837 B16512.88;46120 B16512.89;46906 B16512.90;47071 B16512.91;45867 B16512.92;46122 B16512.93;46907 B16512.94;47072 B16512.95;46917 B16512.96;47081 B16512.97;47178 B16512.98;47221 B16512.99"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14361 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-719059) 67108864, degreeTerms% "14361 1;14366 -1;23442 -1;24104 -1;31967 -1;34601 -1;31975 -1;34612 -1;40242 -1;40842 -1;31986 -1;34615 -1;40243 -1;40843 -1;40250 -1;40852 -1;44704 -1;44769 -1;44080 -1;45078 -1;45824 -1;46110 -1;45842 -1;46120 -1;46933 -1;47071 -1;45882 -1;46122 -1;46934 -1;47072 -1;46941 -1;47081 -1;47188 -1;47221 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14366 B16512.67;23442 B16512.100;24104 B16512.69;31967 B16512.101;34601 B16512.71;31975 B16512.102;34612 B16512.73;40242 B16512.103;40842 B16512.75;31986 B16512.104;34615 B16512.77;40243 B16512.105;40843 B16512.79;40250 B16512.106;40852 B16512.81;44704 B16512.107;44769 B16512.83;44080 B16512.108;45078 B16512.85;45824 B16512.109;46110 B16512.87;45842 B16512.110;46120 B16512.89;46933 B16512.111;47071 B16512.91;45882 B16512.112;46122 B16512.93;46934 B16512.113;47072 B16512.95;46941 B16512.114;47081 B16512.97;47188 B16512.115;47221 B16512.99"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows16544
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16560

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14361 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-897081) 67108864, degreeTerms% "14361 1;14365 -1;30368 -1;31934 -1;31967 -1;34601 -1;37512 -1;40209 -1;40242 -1;40842 -1;37519 -1;40210 -1;40243 -1;40843 -1;42897 -1;44686 -1;44704 -1;44769 -1;40468 -1;45814 -1;45824 -1;46110 -1;43089 -1;46906 -1;46933 -1;47071 -1;43095 -1;46907 -1;46934 -1;47072 -1;43528 -1;47178 -1;47188 -1;47221 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14365 B16512.67;30368 B16512.116;31934 B16512.70;31967 B16512.101;34601 B16512.71;37512 B16512.117;40209 B16512.74;40242 B16512.103;40842 B16512.75;37519 B16512.118;40210 B16512.78;40243 B16512.105;40843 B16512.79;42897 B16512.119;44686 B16512.82;44704 B16512.107;44769 B16512.83;40468 B16512.120;45814 B16512.86;45824 B16512.109;46110 B16512.87;43089 B16512.121;46906 B16512.90;46933 B16512.111;47071 B16512.91;43095 B16512.122;46907 B16512.94;46934 B16512.113;47072 B16512.95;43528 B16512.123;47178 B16512.98;47188 B16512.115;47221 B16512.99"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14361 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-392175) 33554432, degreeTerms% "14361 1;14364 -1;30378 -1;31944 -1;31975 -1;34612 -1;37512 -1;40209 -1;40242 -1;40842 -1;37533 -1;40221 -1;40250 -1;40852 -1;42897 -1;44686 -1;44704 -1;44769 -1;40473 -1;45837 -1;45842 -1;46120 -1;43089 -1;46906 -1;46933 -1;47071 -1;43102 -1;46917 -1;46941 -1;47081 -1;43528 -1;47178 -1;47188 -1;47221 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14364 B16512.67;30378 B16512.125;31944 B16512.72;31975 B16512.102;34612 B16512.73;37512 B16512.117;40209 B16512.74;40242 B16512.103;40842 B16512.75;37533 B16512.126;40221 B16512.80;40250 B16512.106;40852 B16512.81;42897 B16512.119;44686 B16512.82;44704 B16512.107;44769 B16512.83;40473 B16512.127;45837 B16512.88;45842 B16512.110;46120 B16512.89;43089 B16512.121;46906 B16512.90;46933 B16512.111;47071 B16512.91;43102 B16512.128;46917 B16512.96;46941 B16512.114;47081 B16512.97;43528 B16512.123;47178 B16512.98;47188 B16512.115;47221 B16512.99"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14361 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-794963) 67108864, degreeTerms% "14361 1;14363 -1;30392 -1;31950 -1;31986 -1;34615 -1;37519 -1;40210 -1;40243 -1;40843 -1;37533 -1;40221 -1;40250 -1;40852 -1;42897 -1;44686 -1;44704 -1;44769 -1;40499 -1;45867 -1;45882 -1;46122 -1;43095 -1;46907 -1;46934 -1;47072 -1;43102 -1;46917 -1;46941 -1;47081 -1;43528 -1;47178 -1;47188 -1;47221 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14363 B16512.67;30392 B16512.132;31950 B16512.76;31986 B16512.104;34615 B16512.77;37519 B16512.118;40210 B16512.78;40243 B16512.105;40843 B16512.79;37533 B16512.126;40221 B16512.80;40250 B16512.106;40852 B16512.81;42897 B16512.119;44686 B16512.82;44704 B16512.107;44769 B16512.83;40499 B16512.130;45867 B16512.92;45882 B16512.112;46122 B16512.93;43095 B16512.122;46907 B16512.94;46934 B16512.113;47072 B16512.95;43102 B16512.128;46917 B16512.96;46941 B16512.114;47081 B16512.97;43528 B16512.123;47178 B16512.98;47188 B16512.115;47221 B16512.99"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14361 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-880437) 67108864, degreeTerms% "14361 1;14362 -1;38021 -1;44064 -1;44080 -1;45078 -1;40468 -1;45814 -1;45824 -1;46110 -1;40473 -1;45837 -1;45842 -1;46120 -1;43089 -1;46906 -1;46933 -1;47071 -1;40499 -1;45867 -1;45882 -1;46122 -1;43095 -1;46907 -1;46934 -1;47072 -1;43102 -1;46917 -1;46941 -1;47081 -1;43528 -1;47178 -1;47188 -1;47221 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14362 B16512.67;38021 B16512.129;44064 B16512.84;44080 B16512.108;45078 B16512.85;40468 B16512.120;45814 B16512.86;45824 B16512.109;46110 B16512.87;40473 B16512.127;45837 B16512.88;45842 B16512.110;46120 B16512.89;43089 B16512.121;46906 B16512.90;46933 B16512.111;47071 B16512.91;40499 B16512.130;45867 B16512.92;45882 B16512.112;46122 B16512.93;43095 B16512.122;46907 B16512.94;46934 B16512.113;47072 B16512.95;43102 B16512.128;46917 B16512.96;46941 B16512.114;47081 B16512.97;43528 B16512.123;47178 B16512.98;47188 B16512.115;47221 B16512.99"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14368 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-689887) 67108864, degreeTerms% "14368 1;14373 -1;23429 -1;24105 -1;31938 -1;34603 -1;31945 -2;34613 -2;40212 -2;40844 -2;40220 -1;40851 -1;44688 -1;44770 -1;44065 -1;45079 -1;45822 -1;46111 -1;45838 -2;46121 -2;46908 -2;47073 -2;46916 -1;47080 -1;47179 -1;47222 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14373 B16512.67;23429 B16512.68;24105 B16512.69;31938 B16512.70;34603 B16512.71;31945 B16512.72;34613 B16512.73;40212 B16512.74;40844 B16512.75;31945 B16512.76;34613 B16512.77;40212 B16512.78;40844 B16512.79;40220 B16512.80;40851 B16512.81;44688 B16512.82;44770 B16512.83;44065 B16512.84;45079 B16512.85;45822 B16512.86;46111 B16512.87;45838 B16512.152;46121 B16512.89;46908 B16512.90;47073 B16512.91;45838 B16512.153;46121 B16512.93;46908 B16512.94;47073 B16512.95;46916 B16512.96;47080 B16512.97;47179 B16512.98;47222 B16512.99"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14368 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-147997) 8388608, degreeTerms% "14368 1;14372 -1;23443 -1;24105 -1;31971 -1;34603 -1;31976 -2;34613 -2;40245 -2;40844 -2;40249 -1;40851 -1;44706 -1;44770 -1;44081 -1;45079 -1;45832 -1;46111 -1;45843 -2;46121 -2;46935 -2;47073 -2;46940 -1;47080 -1;47189 -1;47222 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14372 B16512.67;23443 B16512.100;24105 B16512.69;31971 B16512.101;34603 B16512.71;31976 B16512.154;34613 B16512.73;40245 B16512.103;40844 B16512.75;31976 B16512.143;34613 B16512.77;40245 B16512.105;40844 B16512.79;40249 B16512.106;40851 B16512.81;44706 B16512.107;44770 B16512.83;44081 B16512.108;45079 B16512.85;45832 B16512.109;46111 B16512.87;45843 B16512.155;46121 B16512.89;46935 B16512.111;47073 B16512.91;45843 B16512.145;46121 B16512.93;46935 B16512.113;47073 B16512.95;46940 B16512.114;47080 B16512.97;47189 B16512.115;47222 B16512.99"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14368 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-265709) 67108864, degreeTerms% "14368 1;14371 -1;30374 -1;31938 -1;31971 -1;34603 -1;37523 -2;40212 -2;40245 -2;40844 -2;42899 -1;44688 -1;44706 -1;44770 -1;40481 -1;45822 -1;45832 -1;46111 -1;43098 -2;46908 -2;46935 -2;47073 -2;43529 -1;47179 -1;47189 -1;47222 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14371 B16512.67;30374 B16512.116;31938 B16512.70;31971 B16512.101;34603 B16512.71;37523 B16512.117;40212 B16512.74;40245 B16512.103;40844 B16512.75;37523 B16512.118;40212 B16512.78;40245 B16512.105;40844 B16512.79;42899 B16512.156;44688 B16512.82;44706 B16512.107;44770 B16512.83;40481 B16512.120;45822 B16512.86;45832 B16512.109;46111 B16512.87;43098 B16512.157;46908 B16512.90;46935 B16512.111;47073 B16512.91;43098 B16512.158;46908 B16512.94;46935 B16512.113;47073 B16512.95;43529 B16512.159;47179 B16512.98;47189 B16512.115;47222 B16512.99"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14368 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-594245) 67108864, degreeTerms% "14368 1;14370 -1;30379 -1;31945 -1;31976 -1;34613 -1;37523 -1;40212 -1;40245 -1;40844 -1;37515 -1;40220 -1;40249 -1;40851 -1;42899 -1;44688 -1;44706 -1;44770 -1;40474 -1;45838 -1;45843 -1;46121 -1;43098 -1;46908 -1;46935 -1;47073 -1;43093 -1;46916 -1;46940 -1;47080 -1;43529 -1;47179 -1;47189 -1;47222 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14370 B16512.124;30379 B16512.160;31945 B16512.72;31976 B16512.154;34613 B16512.73;37523 B16512.117;40212 B16512.74;40245 B16512.103;40844 B16512.75;37515 B16512.126;40220 B16512.80;40249 B16512.106;40851 B16512.81;42899 B16512.156;44688 B16512.82;44706 B16512.107;44770 B16512.83;40474 B16512.161;45838 B16512.152;45843 B16512.155;46121 B16512.89;43098 B16512.157;46908 B16512.90;46935 B16512.111;47073 B16512.91;43093 B16512.128;46916 B16512.96;46940 B16512.114;47080 B16512.97;43529 B16512.159;47179 B16512.98;47189 B16512.115;47222 B16512.99"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-594245) 67108864, degreeTerms% "14368 1;14370 -1;30379 -1;31945 -1;31976 -1;34613 -1;37523 -1;40212 -1;40245 -1;40844 -1;37515 -1;40220 -1;40249 -1;40851 -1;42899 -1;44688 -1;44706 -1;44770 -1;40474 -1;45838 -1;45843 -1;46121 -1;43098 -1;46908 -1;46935 -1;47073 -1;43093 -1;46916 -1;46940 -1;47080 -1;43529 -1;47179 -1;47189 -1;47222 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14368 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-544945) 33554432, degreeTerms% "14368 1;14369 -1;38022 -1;44065 -1;44081 -1;45079 -1;40481 -1;45822 -1;45832 -1;46111 -1;40474 -2;45838 -2;45843 -2;46121 -2;43098 -2;46908 -2;46935 -2;47073 -2;43093 -1;46916 -1;46940 -1;47080 -1;43529 -1;47179 -1;47189 -1;47222 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14369 B16512.67;38022 B16512.162;44065 B16512.84;44081 B16512.108;45079 B16512.85;40481 B16512.120;45822 B16512.86;45832 B16512.109;46111 B16512.87;40474 B16512.161;45838 B16512.152;45843 B16512.155;46121 B16512.89;43098 B16512.157;46908 B16512.90;46935 B16512.111;47073 B16512.91;40474 B16512.163;45838 B16512.153;45843 B16512.145;46121 B16512.93;43098 B16512.158;46908 B16512.94;46935 B16512.113;47073 B16512.95;43093 B16512.128;46916 B16512.96;46940 B16512.114;47080 B16512.97;43529 B16512.159;47179 B16512.98;47189 B16512.115;47222 B16512.99"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14374 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3207219) 67108864, degreeTerms% "14374 1;14378 -1;23430 -1;24106 -1;31951 -3;34623 -3;40231 -3;40854 -3;44696 -1;44771 -1;44050 -1;45065 -1;45853 -3;46123 -3;46918 -3;47082 -3;47180 -1;47223 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14378 B16512.67;23430 B16512.68;24106 B16512.69;31951 B16512.70;34623 B16512.71;31951 B16512.72;34623 B16512.73;40231 B16512.74;40854 B16512.75;31951 B16512.76;34623 B16512.77;40231 B16512.78;40854 B16512.79;40231 B16512.80;40854 B16512.81;44696 B16512.82;44771 B16512.83;44050 B16512.84;45065 B16512.85;45853 B16512.86;46123 B16512.87;45853 B16512.88;46123 B16512.89;46918 B16512.90;47082 B16512.91;45853 B16512.92;46123 B16512.93;46918 B16512.94;47082 B16512.95;46918 B16512.96;47082 B16512.97;47180 B16512.98;47223 B16512.99"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14374 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2997355) 67108864, degreeTerms% "14374 1;14377 -1;23444 -1;24106 -1;31987 -3;34623 -3;40252 -3;40854 -3;44708 -1;44771 -1;44071 -1;45065 -1;45873 -3;46123 -3;46942 -3;47082 -3;47190 -1;47223 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14377 B16512.67;23444 B16512.100;24106 B16512.69;31987 B16512.101;34623 B16512.71;31987 B16512.102;34623 B16512.73;40252 B16512.103;40854 B16512.75;31987 B16512.104;34623 B16512.77;40252 B16512.105;40854 B16512.79;40252 B16512.106;40854 B16512.81;44708 B16512.107;44771 B16512.83;44071 B16512.108;45065 B16512.85;45873 B16512.109;46123 B16512.87;45873 B16512.110;46123 B16512.89;46942 B16512.111;47082 B16512.91;45873 B16512.112;46123 B16512.93;46942 B16512.113;47082 B16512.95;46942 B16512.114;47082 B16512.97;47190 B16512.115;47223 B16512.99"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14374 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-242487) 67108864, degreeTerms% "14374 1;14376 -1;30393 -1;31951 -1;31987 -1;34623 -1;37543 -2;40231 -2;40252 -2;40854 -2;42913 -1;44696 -1;44708 -1;44771 -1;40489 -1;45853 -1;45873 -1;46123 -1;43119 -2;46918 -2;46942 -2;47082 -2;43537 -1;47180 -1;47190 -1;47223 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14376 B16512.164;30393 B16512.116;31951 B16512.70;31987 B16512.101;34623 B16512.71;37543 B16512.117;40231 B16512.74;40252 B16512.103;40854 B16512.75;37543 B16512.118;40231 B16512.78;40252 B16512.105;40854 B16512.79;42913 B16512.119;44696 B16512.82;44708 B16512.107;44771 B16512.83;40489 B16512.120;45853 B16512.86;45873 B16512.109;46123 B16512.87;43119 B16512.121;46918 B16512.90;46942 B16512.111;47082 B16512.91;43119 B16512.122;46918 B16512.94;46942 B16512.113;47082 B16512.95;43537 B16512.123;47180 B16512.98;47190 B16512.115;47223 B16512.99"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-242487) 67108864, degreeTerms% "14374 1;14376 -1;30393 -1;31951 -1;31987 -1;34623 -1;37543 -2;40231 -2;40252 -2;40854 -2;42913 -1;44696 -1;44708 -1;44771 -1;40489 -1;45853 -1;45873 -1;46123 -1;43119 -2;46918 -2;46942 -2;47082 -2;43537 -1;47180 -1;47190 -1;47223 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def row14 : WeightedRow := ⟨mkRat (-242487) 67108864, degreeTerms% "14374 1;14376 -1;30393 -1;31951 -1;31987 -1;34623 -1;37543 -2;40231 -2;40252 -2;40854 -2;42913 -1;44696 -1;44708 -1;44771 -1;40489 -1;45853 -1;45873 -1;46123 -1;43119 -2;46918 -2;46942 -2;47082 -2;43537 -1;47180 -1;47190 -1;47223 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14374 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-206823) 16777216, degreeTerms% "14374 1;14375 -1;38010 -1;44050 -1;44071 -1;45065 -1;40489 -3;45853 -3;45873 -3;46123 -3;43119 -3;46918 -3;46942 -3;47082 -3;43537 -1;47180 -1;47190 -1;47223 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14375 B16512.67;38010 B16512.129;44050 B16512.84;44071 B16512.108;45065 B16512.85;40489 B16512.120;45853 B16512.86;45873 B16512.109;46123 B16512.87;40489 B16512.127;45853 B16512.88;45873 B16512.110;46123 B16512.89;43119 B16512.121;46918 B16512.90;46942 B16512.111;47082 B16512.91;40489 B16512.130;45853 B16512.92;45873 B16512.112;46123 B16512.93;43119 B16512.122;46918 B16512.94;46942 B16512.113;47082 B16512.95;43119 B16512.128;46918 B16512.96;46942 B16512.114;47082 B16512.97;43537 B16512.123;47180 B16512.98;47190 B16512.115;47223 B16512.99"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows16560
end
end

/- ENReplay.Batches.Degree.B0259 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows16576

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14379 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-272597) 33554432, degreeTerms% "14379 1;14382 -1;23433 -1;24108 -1;31957 -3;34624 -3;40234 -3;40855 -3;44698 -1;44772 -1;44053 -1;45068 -1;45856 -3;46124 -3;46921 -3;47083 -3;47183 -1;47224 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14382 B16512.133;23433 B16512.68;24108 B16512.69;31957 B16512.70;34624 B16512.71;31957 B16512.72;34624 B16512.73;40234 B16512.74;40855 B16512.75;31957 B16512.76;34624 B16512.77;40234 B16512.78;40855 B16512.79;40234 B16512.80;40855 B16512.81;44698 B16512.82;44772 B16512.83;44053 B16512.84;45068 B16512.85;45856 B16512.86;46124 B16512.87;45856 B16512.88;46124 B16512.89;46921 B16512.90;47083 B16512.91;45856 B16512.92;46124 B16512.93;46921 B16512.94;47083 B16512.95;46921 B16512.96;47083 B16512.97;47183 B16512.98;47224 B16512.99"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-272597) 33554432, degreeTerms% "14379 1;14382 -1;23433 -1;24108 -1;31957 -3;34624 -3;40234 -3;40855 -3;44698 -1;44772 -1;44053 -1;45068 -1;45856 -3;46124 -3;46921 -3;47083 -3;47183 -1;47224 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14379 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (432377) 67108864, degreeTerms% "14379 1;14381 -1;30394 -1;31957 -2;34624 -1;37544 -2;40234 -4;40855 -2;42914 -1;44698 -2;44772 -1;40490 -1;45856 -2;46124 -1;43120 -2;46921 -4;47083 -2;43538 -1;47183 -2;47224 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14381 B16512.164;30394 B16512.116;31957 B16512.70;31957 B16512.101;34624 B16512.71;37544 B16512.117;40234 B16512.74;40234 B16512.103;40855 B16512.75;37544 B16512.118;40234 B16512.78;40234 B16512.105;40855 B16512.79;42914 B16512.119;44698 B16512.82;44698 B16512.107;44772 B16512.83;40490 B16512.120;45856 B16512.86;45856 B16512.109;46124 B16512.87;43120 B16512.121;46921 B16512.90;46921 B16512.111;47083 B16512.91;43120 B16512.122;46921 B16512.94;46921 B16512.113;47083 B16512.95;43538 B16512.123;47183 B16512.98;47183 B16512.115;47224 B16512.99"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (432377) 67108864, degreeTerms% "14379 1;14381 -1;30394 -1;31957 -2;34624 -1;37544 -2;40234 -4;40855 -2;42914 -1;44698 -2;44772 -1;40490 -1;45856 -2;46124 -1;43120 -2;46921 -4;47083 -2;43538 -1;47183 -2;47224 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def row4 : WeightedRow := ⟨mkRat (432377) 67108864, degreeTerms% "14379 1;14381 -1;30394 -1;31957 -2;34624 -1;37544 -2;40234 -4;40855 -2;42914 -1;44698 -2;44772 -1;40490 -1;45856 -2;46124 -1;43120 -2;46921 -4;47083 -2;43538 -1;47183 -2;47224 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14379 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1088415) 67108864, degreeTerms% "14379 1;14380 -1;38011 -1;44053 -2;45068 -1;40490 -3;45856 -6;46124 -3;43120 -3;46921 -6;47083 -3;43538 -1;47183 -2;47224 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14380 B16512.67;38011 B16512.129;44053 B16512.84;44053 B16512.108;45068 B16512.85;40490 B16512.120;45856 B16512.86;45856 B16512.109;46124 B16512.87;40490 B16512.127;45856 B16512.88;45856 B16512.110;46124 B16512.89;43120 B16512.121;46921 B16512.90;46921 B16512.111;47083 B16512.91;40490 B16512.130;45856 B16512.92;45856 B16512.112;46124 B16512.93;43120 B16512.122;46921 B16512.94;46921 B16512.113;47083 B16512.95;43120 B16512.128;46921 B16512.96;46921 B16512.114;47083 B16512.97;43538 B16512.123;47183 B16512.98;47183 B16512.115;47224 B16512.99"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14383 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1120841) 33554432, degreeTerms% "14383 1;14388 -1;23434 -1;24110 -1;31954 -2;34625 -2;40235 -1;40856 -1;31958 -1;34627 -1;40236 -2;40857 -2;44699 -1;44773 -1;44056 -1;45072 -1;45836 -2;46127 -2;46924 -1;47086 -1;45859 -1;46128 -1;46925 -2;47087 -2;47184 -1;47225 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14388 B16512.67;23434 B16512.68;24110 B16512.69;31954 B16512.70;34625 B16512.71;31954 B16512.72;34625 B16512.73;40235 B16512.74;40856 B16512.75;31958 B16512.76;34627 B16512.77;40236 B16512.78;40857 B16512.79;40236 B16512.80;40857 B16512.81;44699 B16512.82;44773 B16512.83;44056 B16512.84;45072 B16512.85;45836 B16512.86;46127 B16512.87;45836 B16512.88;46127 B16512.89;46924 B16512.90;47086 B16512.91;45859 B16512.92;46128 B16512.93;46925 B16512.94;47087 B16512.95;46925 B16512.96;47087 B16512.97;47184 B16512.98;47225 B16512.99"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14383 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-817269) 33554432, degreeTerms% "14383 1;14387 -1;23445 -1;24110 -1;31977 -2;34625 -2;40253 -1;40856 -1;31988 -1;34627 -1;40254 -2;40857 -2;44709 -1;44773 -1;44074 -1;45072 -1;45840 -2;46127 -2;46945 -1;47086 -1;45876 -1;46128 -1;46946 -2;47087 -2;47191 -1;47225 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14387 B16512.67;23445 B16512.100;24110 B16512.69;31977 B16512.101;34625 B16512.71;31977 B16512.102;34625 B16512.73;40253 B16512.103;40856 B16512.75;31988 B16512.104;34627 B16512.77;40254 B16512.105;40857 B16512.79;40254 B16512.106;40857 B16512.81;44709 B16512.107;44773 B16512.83;44074 B16512.108;45072 B16512.85;45840 B16512.109;46127 B16512.87;45840 B16512.110;46127 B16512.89;46945 B16512.111;47086 B16512.91;45876 B16512.112;46128 B16512.93;46946 B16512.113;47087 B16512.95;46946 B16512.114;47087 B16512.97;47191 B16512.115;47225 B16512.99"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14383 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-216889) 67108864, degreeTerms% "14383 1;14386 -1;30380 -1;31954 -1;31977 -1;34625 -1;37516 -1;40235 -1;40253 -1;40856 -1;37534 -1;40236 -1;40254 -1;40857 -1;42901 -1;44699 -1;44709 -1;44773 -1;40470 -1;45836 -1;45840 -1;46127 -1;43091 -1;46924 -1;46945 -1;47086 -1;43100 -1;46925 -1;46946 -1;47087 -1;43530 -1;47184 -1;47191 -1;47225 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14386 B16512.131;30380 B16512.116;31954 B16512.70;31977 B16512.101;34625 B16512.71;37516 B16512.117;40235 B16512.74;40253 B16512.103;40856 B16512.75;37534 B16512.118;40236 B16512.78;40254 B16512.105;40857 B16512.79;42901 B16512.119;44699 B16512.82;44709 B16512.107;44773 B16512.83;40470 B16512.120;45836 B16512.86;45840 B16512.109;46127 B16512.87;43091 B16512.121;46924 B16512.90;46945 B16512.111;47086 B16512.91;43100 B16512.122;46925 B16512.94;46946 B16512.113;47087 B16512.95;43530 B16512.123;47184 B16512.98;47191 B16512.115;47225 B16512.99"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-216889) 67108864, degreeTerms% "14383 1;14386 -1;30380 -1;31954 -1;31977 -1;34625 -1;37516 -1;40235 -1;40253 -1;40856 -1;37534 -1;40236 -1;40254 -1;40857 -1;42901 -1;44699 -1;44709 -1;44773 -1;40470 -1;45836 -1;45840 -1;46127 -1;43091 -1;46924 -1;46945 -1;47086 -1;43100 -1;46925 -1;46946 -1;47087 -1;43530 -1;47184 -1;47191 -1;47225 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14383 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1573861) 67108864, degreeTerms% "14383 1;14385 -1;30395 -1;31958 -1;31988 -1;34627 -1;37534 -2;40236 -2;40254 -2;40857 -2;42901 -1;44699 -1;44709 -1;44773 -1;40492 -1;45859 -1;45876 -1;46128 -1;43100 -2;46925 -2;46946 -2;47087 -2;43530 -1;47184 -1;47191 -1;47225 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14385 B16512.67;30395 B16512.132;31958 B16512.76;31988 B16512.104;34627 B16512.77;37534 B16512.118;40236 B16512.78;40254 B16512.105;40857 B16512.79;37534 B16512.126;40236 B16512.80;40254 B16512.106;40857 B16512.81;42901 B16512.119;44699 B16512.82;44709 B16512.107;44773 B16512.83;40492 B16512.130;45859 B16512.92;45876 B16512.112;46128 B16512.93;43100 B16512.122;46925 B16512.94;46946 B16512.113;47087 B16512.95;43100 B16512.128;46925 B16512.96;46946 B16512.114;47087 B16512.97;43530 B16512.123;47184 B16512.98;47191 B16512.115;47225 B16512.99"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14383 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-153873) 33554432, degreeTerms% "14383 1;14384 -1;38013 -1;44056 -1;44074 -1;45072 -1;40470 -2;45836 -2;45840 -2;46127 -2;43091 -1;46924 -1;46945 -1;47086 -1;40492 -1;45859 -1;45876 -1;46128 -1;43100 -2;46925 -2;46946 -2;47087 -2;43530 -1;47184 -1;47191 -1;47225 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14384 B16512.67;38013 B16512.129;44056 B16512.84;44074 B16512.108;45072 B16512.85;40470 B16512.120;45836 B16512.86;45840 B16512.109;46127 B16512.87;40470 B16512.127;45836 B16512.88;45840 B16512.110;46127 B16512.89;43091 B16512.121;46924 B16512.90;46945 B16512.111;47086 B16512.91;40492 B16512.130;45859 B16512.92;45876 B16512.112;46128 B16512.93;43100 B16512.122;46925 B16512.94;46946 B16512.113;47087 B16512.95;43100 B16512.128;46925 B16512.96;46946 B16512.114;47087 B16512.97;43530 B16512.123;47184 B16512.98;47191 B16512.115;47225 B16512.99"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14389 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-64075) 67108864, degreeTerms% "14389 1;14393 -1;23446 -1;24111 -1;31972 -2;34628 -2;40256 -1;40858 -1;31989 -1;34634 -1;40259 -2;40860 -2;44711 -1;44774 -1;44082 -1;45082 -1;45833 -2;46136 -2;46956 -1;47097 -1;45883 -1;46139 -1;46958 -2;47099 -2;47192 -1;47226 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14393 B16512.133;23446 B16512.68;24111 B16512.69;31972 B16512.70;34628 B16512.71;31972 B16512.72;34628 B16512.73;40256 B16512.74;40858 B16512.75;31989 B16512.76;34634 B16512.77;40259 B16512.78;40860 B16512.79;40259 B16512.80;40860 B16512.81;44711 B16512.82;44774 B16512.83;44082 B16512.84;45082 B16512.85;45833 B16512.86;46136 B16512.87;45833 B16512.88;46136 B16512.89;46956 B16512.90;47097 B16512.91;45883 B16512.92;46139 B16512.93;46958 B16512.94;47099 B16512.95;46958 B16512.96;47099 B16512.97;47192 B16512.98;47226 B16512.99"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-64075) 67108864, degreeTerms% "14389 1;14393 -1;23446 -1;24111 -1;31972 -2;34628 -2;40256 -1;40858 -1;31989 -1;34634 -1;40259 -2;40860 -2;44711 -1;44774 -1;44082 -1;45082 -1;45833 -2;46136 -2;46956 -1;47097 -1;45883 -1;46139 -1;46958 -2;47099 -2;47192 -1;47226 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14389 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-129165) 67108864, degreeTerms% "14389 1;14392 -1;30375 -1;31972 -2;34628 -1;37511 -1;40256 -2;40858 -1;37529 -1;40259 -2;40860 -1;42895 -1;44711 -2;44774 -1;40466 -1;45833 -2;46136 -1;43087 -1;46956 -2;47097 -1;43094 -1;46958 -2;47099 -1;43526 -1;47192 -2;47226 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14392 B16512.131;30375 B16512.116;31972 B16512.70;31972 B16512.101;34628 B16512.71;37511 B16512.117;40256 B16512.74;40256 B16512.103;40858 B16512.75;37529 B16512.118;40259 B16512.78;40259 B16512.105;40860 B16512.79;42895 B16512.119;44711 B16512.82;44711 B16512.107;44774 B16512.83;40466 B16512.120;45833 B16512.86;45833 B16512.109;46136 B16512.87;43087 B16512.121;46956 B16512.90;46956 B16512.111;47097 B16512.91;43094 B16512.122;46958 B16512.94;46958 B16512.113;47099 B16512.95;43526 B16512.123;47192 B16512.98;47192 B16512.115;47226 B16512.99"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-129165) 67108864, degreeTerms% "14389 1;14392 -1;30375 -1;31972 -2;34628 -1;37511 -1;40256 -2;40858 -1;37529 -1;40259 -2;40860 -1;42895 -1;44711 -2;44774 -1;40466 -1;45833 -2;46136 -1;43087 -1;46956 -2;47097 -1;43094 -1;46958 -2;47099 -1;43526 -1;47192 -2;47226 -1"⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows16576
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16592

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14389 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (13253) 67108864, degreeTerms% "14389 1;14391 -1;30396 -1;31989 -2;34634 -1;37529 -2;40259 -4;40860 -2;42895 -1;44711 -2;44774 -1;40498 -1;45883 -2;46139 -1;43094 -2;46958 -4;47099 -2;43526 -1;47192 -2;47226 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14391 B16512.67;30396 B16512.132;31989 B16512.76;31989 B16512.104;34634 B16512.77;37529 B16512.118;40259 B16512.78;40259 B16512.105;40860 B16512.79;37529 B16512.126;40259 B16512.80;40259 B16512.106;40860 B16512.81;42895 B16512.119;44711 B16512.82;44711 B16512.107;44774 B16512.83;40498 B16512.130;45883 B16512.92;45883 B16512.112;46139 B16512.93;43094 B16512.122;46958 B16512.94;46958 B16512.113;47099 B16512.95;43094 B16512.128;46958 B16512.96;46958 B16512.114;47099 B16512.97;43526 B16512.123;47192 B16512.98;47192 B16512.115;47226 B16512.99"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14389 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-726075) 67108864, degreeTerms% "14389 1;14390 -1;38019 -1;44082 -2;45082 -1;40466 -2;45833 -4;46136 -2;43087 -1;46956 -2;47097 -1;40498 -1;45883 -2;46139 -1;43094 -2;46958 -4;47099 -2;43526 -1;47192 -2;47226 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14390 B16512.67;38019 B16512.129;44082 B16512.84;44082 B16512.108;45082 B16512.85;40466 B16512.120;45833 B16512.86;45833 B16512.109;46136 B16512.87;40466 B16512.127;45833 B16512.88;45833 B16512.110;46136 B16512.89;43087 B16512.121;46956 B16512.90;46956 B16512.111;47097 B16512.91;40498 B16512.130;45883 B16512.92;45883 B16512.112;46139 B16512.93;43094 B16512.122;46958 B16512.94;46958 B16512.113;47099 B16512.95;43094 B16512.128;46958 B16512.96;46958 B16512.114;47099 B16512.97;43526 B16512.123;47192 B16512.98;47192 B16512.115;47226 B16512.99"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14394 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-507433) 67108864, degreeTerms% "14394 1;14398 -1;23447 -1;24112 -1;31973 -1;34629 -1;31978 -2;34631 -2;40257 -2;40859 -2;40261 -1;40862 -1;44712 -1;44775 -1;44083 -1;45083 -1;45834 -1;46137 -1;45844 -2;46138 -2;46957 -2;47098 -2;46959 -1;47100 -1;47193 -1;47227 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14398 B16512.133;23447 B16512.68;24112 B16512.69;31973 B16512.70;34629 B16512.71;31978 B16512.72;34631 B16512.73;40257 B16512.74;40859 B16512.75;31978 B16512.76;34631 B16512.77;40257 B16512.78;40859 B16512.79;40261 B16512.80;40862 B16512.81;44712 B16512.82;44775 B16512.83;44083 B16512.84;45083 B16512.85;45834 B16512.86;46137 B16512.87;45844 B16512.88;46138 B16512.89;46957 B16512.90;47098 B16512.91;45844 B16512.92;46138 B16512.93;46957 B16512.94;47098 B16512.95;46959 B16512.96;47100 B16512.97;47193 B16512.98;47227 B16512.99"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-507433) 67108864, degreeTerms% "14394 1;14398 -1;23447 -1;24112 -1;31973 -1;34629 -1;31978 -2;34631 -2;40257 -2;40859 -2;40261 -1;40862 -1;44712 -1;44775 -1;44083 -1;45083 -1;45834 -1;46137 -1;45844 -2;46138 -2;46957 -2;47098 -2;46959 -1;47100 -1;47193 -1;47227 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14394 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-158489) 33554432, degreeTerms% "14394 1;14397 -1;30376 -1;31973 -2;34629 -1;37513 -2;40257 -4;40859 -2;42896 -1;44712 -2;44775 -1;40467 -1;45834 -2;46137 -1;43088 -2;46957 -4;47098 -2;43527 -1;47193 -2;47227 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14397 B16512.67;30376 B16512.116;31973 B16512.70;31973 B16512.101;34629 B16512.71;37513 B16512.117;40257 B16512.74;40257 B16512.103;40859 B16512.75;37513 B16512.118;40257 B16512.78;40257 B16512.105;40859 B16512.79;42896 B16512.119;44712 B16512.82;44712 B16512.107;44775 B16512.83;40467 B16512.120;45834 B16512.86;45834 B16512.109;46137 B16512.87;43088 B16512.121;46957 B16512.90;46957 B16512.111;47098 B16512.91;43088 B16512.122;46957 B16512.94;46957 B16512.113;47098 B16512.95;43527 B16512.123;47193 B16512.98;47193 B16512.115;47227 B16512.99"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14394 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (140857) 33554432, degreeTerms% "14394 1;14396 -1;30381 -1;31978 -2;34631 -1;37513 -1;40257 -2;40859 -1;37531 -1;40261 -2;40862 -1;42896 -1;44712 -2;44775 -1;40472 -1;45844 -2;46138 -1;43088 -1;46957 -2;47098 -1;43097 -1;46959 -2;47100 -1;43527 -1;47193 -2;47227 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14396 B16512.124;30381 B16512.125;31978 B16512.72;31978 B16512.102;34631 B16512.73;37513 B16512.117;40257 B16512.74;40257 B16512.103;40859 B16512.75;37531 B16512.126;40261 B16512.80;40261 B16512.106;40862 B16512.81;42896 B16512.119;44712 B16512.82;44712 B16512.107;44775 B16512.83;40472 B16512.127;45844 B16512.88;45844 B16512.110;46138 B16512.89;43088 B16512.121;46957 B16512.90;46957 B16512.111;47098 B16512.91;43097 B16512.128;46959 B16512.96;46959 B16512.114;47100 B16512.97;43527 B16512.123;47193 B16512.98;47193 B16512.115;47227 B16512.99"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (140857) 33554432, degreeTerms% "14394 1;14396 -1;30381 -1;31978 -2;34631 -1;37513 -1;40257 -2;40859 -1;37531 -1;40261 -2;40862 -1;42896 -1;44712 -2;44775 -1;40472 -1;45844 -2;46138 -1;43088 -1;46957 -2;47098 -1;43097 -1;46959 -2;47100 -1;43527 -1;47193 -2;47227 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14394 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1035623) 67108864, degreeTerms% "14394 1;14395 -1;38020 -1;44083 -2;45083 -1;40467 -1;45834 -2;46137 -1;40472 -2;45844 -4;46138 -2;43088 -2;46957 -4;47098 -2;43097 -1;46959 -2;47100 -1;43527 -1;47193 -2;47227 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14395 B16512.67;38020 B16512.129;44083 B16512.84;44083 B16512.108;45083 B16512.85;40467 B16512.120;45834 B16512.86;45834 B16512.109;46137 B16512.87;40472 B16512.127;45844 B16512.88;45844 B16512.110;46138 B16512.89;43088 B16512.121;46957 B16512.90;46957 B16512.111;47098 B16512.91;40472 B16512.130;45844 B16512.92;45844 B16512.112;46138 B16512.93;43088 B16512.122;46957 B16512.94;46957 B16512.113;47098 B16512.95;43097 B16512.128;46959 B16512.96;46959 B16512.114;47100 B16512.97;43527 B16512.123;47193 B16512.98;47193 B16512.115;47227 B16512.99"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14399 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1159751) 33554432, degreeTerms% "14399 1;14402 -1;23448 -1;24113 -1;31990 -3;34635 -3;40265 -3;40864 -3;44717 -1;44777 -1;44114 -1;45084 -1;46040 -3;46140 -3;46960 -3;47101 -3;47194 -1;47228 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14402 B16512.165;23448 B16512.166;24113 B16512.167;31990 B16512.168;34635 B16512.169;31990 B16512.170;34635 B16512.171;40265 B16512.172;40864 B16512.173;31990 B16512.174;34635 B16512.175;40265 B16512.176;40864 B16512.177;40265 B16512.178;40864 B16512.179;44717 B16512.180;44777 B16512.181;44114 B16512.182;45084 B16512.183;46040 B16512.184;46140 B16512.185;46040 B16512.186;46140 B16512.187;46960 B16512.188;47101 B16512.189;46040 B16512.190;46140 B16512.191;46960 B16512.192;47101 B16512.193;46960 B16512.194;47101 B16512.195;47194 B16512.196;47228 B16512.197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1159751) 33554432, degreeTerms% "14399 1;14402 -1;23448 -1;24113 -1;31990 -3;34635 -3;40265 -3;40864 -3;44717 -1;44777 -1;44114 -1;45084 -1;46040 -3;46140 -3;46960 -3;47101 -3;47194 -1;47228 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14399 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-493641) 16777216, degreeTerms% "14399 1;14401 -1;30850 -1;31990 -2;34635 -1;39801 -2;40265 -4;40864 -2;44573 -1;44717 -2;44777 -1;44509 -1;46040 -2;46140 -1;46856 -2;46960 -4;47101 -2;47163 -1;47194 -2;47228 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14401 B16512.198;30850 B16512.199;31990 B16512.168;31990 B16512.200;34635 B16512.169;39801 B16512.201;40265 B16512.172;40265 B16512.202;40864 B16512.173;39801 B16512.203;40265 B16512.176;40265 B16512.204;40864 B16512.177;44573 B16512.205;44717 B16512.180;44717 B16512.206;44777 B16512.181;44509 B16512.207;46040 B16512.184;46040 B16512.208;46140 B16512.185;46856 B16512.209;46960 B16512.188;46960 B16512.210;47101 B16512.189;46856 B16512.211;46960 B16512.192;46960 B16512.212;47101 B16512.193;47163 B16512.213;47194 B16512.196;47194 B16512.214;47228 B16512.197"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-493641) 16777216, degreeTerms% "14399 1;14401 -1;30850 -1;31990 -2;34635 -1;39801 -2;40265 -4;40864 -2;44573 -1;44717 -2;44777 -1;44509 -1;46040 -2;46140 -1;46856 -2;46960 -4;47101 -2;47163 -1;47194 -2;47228 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def row12 : WeightedRow := ⟨mkRat (-493641) 16777216, degreeTerms% "14399 1;14401 -1;30850 -1;31990 -2;34635 -1;39801 -2;40265 -4;40864 -2;44573 -1;44717 -2;44777 -1;44509 -1;46040 -2;46140 -1;46856 -2;46960 -4;47101 -2;47163 -1;47194 -2;47228 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14399 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1254879) 33554432, degreeTerms% "14399 1;14400 -1;43669 -1;44114 -2;45084 -1;44509 -3;46040 -6;46140 -3;46856 -3;46960 -6;47101 -3;47163 -1;47194 -2;47228 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14400 B16512.215;43669 B16512.216;44114 B16512.182;44114 B16512.217;45084 B16512.183;44509 B16512.207;46040 B16512.184;46040 B16512.208;46140 B16512.185;44509 B16512.218;46040 B16512.186;46040 B16512.219;46140 B16512.187;46856 B16512.209;46960 B16512.188;46960 B16512.210;47101 B16512.189;44509 B16512.220;46040 B16512.190;46040 B16512.221;46140 B16512.191;46856 B16512.211;46960 B16512.192;46960 B16512.212;47101 B16512.193;46856 B16512.222;46960 B16512.194;46960 B16512.223;47101 B16512.195;47163 B16512.213;47194 B16512.196;47194 B16512.214;47228 B16512.197"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14403 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-246249) 8388608, degreeTerms% "14403 1;14408 -1;23449 -1;24114 -1;31991 -1;34636 -1;31992 -2;34637 -2;40266 -2;40865 -2;40267 -1;40866 -1;44718 -1;44778 -1;44115 -1;45086 -1;46042 -1;46142 -1;46043 -2;46143 -2;46962 -2;47103 -2;46963 -1;47104 -1;47196 -1;47230 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14408 B16512.215;23449 B16512.166;24114 B16512.167;31991 B16512.168;34636 B16512.169;31992 B16512.170;34637 B16512.171;40266 B16512.172;40865 B16512.173;31992 B16512.174;34637 B16512.175;40266 B16512.176;40865 B16512.177;40267 B16512.178;40866 B16512.179;44718 B16512.180;44778 B16512.181;44115 B16512.182;45086 B16512.183;46042 B16512.184;46142 B16512.185;46043 B16512.186;46143 B16512.187;46962 B16512.188;47103 B16512.189;46043 B16512.190;46143 B16512.191;46962 B16512.192;47103 B16512.193;46963 B16512.194;47104 B16512.195;47196 B16512.196;47230 B16512.197"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14403 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2894899) 67108864, degreeTerms% "14403 1;14407 -1;23452 -1;24114 -1;31995 -1;34636 -1;31996 -2;34637 -2;40270 -2;40865 -2;40271 -1;40866 -1;44721 -1;44778 -1;44119 -1;45086 -1;46045 -1;46142 -1;46046 -2;46143 -2;46965 -2;47103 -2;46966 -1;47104 -1;47198 -1;47230 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14407 B16512.215;23452 B16512.224;24114 B16512.167;31995 B16512.200;34636 B16512.169;31996 B16512.225;34637 B16512.171;40270 B16512.202;40865 B16512.173;31996 B16512.226;34637 B16512.175;40270 B16512.204;40865 B16512.177;40271 B16512.227;40866 B16512.179;44721 B16512.206;44778 B16512.181;44119 B16512.217;45086 B16512.183;46045 B16512.208;46142 B16512.185;46046 B16512.219;46143 B16512.187;46965 B16512.210;47103 B16512.189;46046 B16512.221;46143 B16512.191;46965 B16512.212;47103 B16512.193;46966 B16512.223;47104 B16512.195;47198 B16512.214;47230 B16512.197"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows16592
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16608

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14403 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1969207) 67108864, degreeTerms% "14403 1;14406 -1;30831 -1;31991 -1;31995 -1;34636 -1;39802 -2;40266 -2;40270 -2;40865 -2;44574 -1;44718 -1;44721 -1;44778 -1;44479 -1;46042 -1;46045 -1;46142 -1;46857 -2;46962 -2;46965 -2;47103 -2;47164 -1;47196 -1;47198 -1;47230 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14406 B16512.215;30831 B16512.199;31991 B16512.168;31995 B16512.200;34636 B16512.169;39802 B16512.201;40266 B16512.172;40270 B16512.202;40865 B16512.173;39802 B16512.203;40266 B16512.176;40270 B16512.204;40865 B16512.177;44574 B16512.205;44718 B16512.180;44721 B16512.206;44778 B16512.181;44479 B16512.207;46042 B16512.184;46045 B16512.208;46142 B16512.185;46857 B16512.209;46962 B16512.188;46965 B16512.210;47103 B16512.189;46857 B16512.211;46962 B16512.192;46965 B16512.212;47103 B16512.193;47164 B16512.213;47196 B16512.196;47198 B16512.214;47230 B16512.197"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14403 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1305135) 67108864, degreeTerms% "14403 1;14405 -1;30851 -1;31992 -1;31996 -1;34637 -1;39802 -1;40266 -1;40270 -1;40865 -1;39803 -1;40267 -1;40271 -1;40866 -1;44574 -1;44718 -1;44721 -1;44778 -1;44510 -1;46043 -1;46046 -1;46143 -1;46857 -1;46962 -1;46965 -1;47103 -1;46858 -1;46963 -1;46966 -1;47104 -1;47164 -1;47196 -1;47198 -1;47230 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14405 B16512.228;30851 B16512.229;31992 B16512.170;31996 B16512.225;34637 B16512.171;39802 B16512.201;40266 B16512.172;40270 B16512.202;40865 B16512.173;39803 B16512.230;40267 B16512.178;40271 B16512.227;40866 B16512.179;44574 B16512.205;44718 B16512.180;44721 B16512.206;44778 B16512.181;44510 B16512.218;46043 B16512.186;46046 B16512.219;46143 B16512.187;46857 B16512.209;46962 B16512.188;46965 B16512.210;47103 B16512.189;46858 B16512.222;46963 B16512.194;46966 B16512.223;47104 B16512.195;47164 B16512.213;47196 B16512.196;47198 B16512.214;47230 B16512.197"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1305135) 67108864, degreeTerms% "14403 1;14405 -1;30851 -1;31992 -1;31996 -1;34637 -1;39802 -1;40266 -1;40270 -1;40865 -1;39803 -1;40267 -1;40271 -1;40866 -1;44574 -1;44718 -1;44721 -1;44778 -1;44510 -1;46043 -1;46046 -1;46143 -1;46857 -1;46962 -1;46965 -1;47103 -1;46858 -1;46963 -1;46966 -1;47104 -1;47164 -1;47196 -1;47198 -1;47230 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14403 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-252971) 8388608, degreeTerms% "14403 1;14404 -1;43670 -1;44115 -1;44119 -1;45086 -1;44479 -1;46042 -1;46045 -1;46142 -1;44510 -2;46043 -2;46046 -2;46143 -2;46857 -2;46962 -2;46965 -2;47103 -2;46858 -1;46963 -1;46966 -1;47104 -1;47164 -1;47196 -1;47198 -1;47230 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14404 B16512.215;43670 B16512.216;44115 B16512.182;44119 B16512.217;45086 B16512.183;44479 B16512.207;46042 B16512.184;46045 B16512.208;46142 B16512.185;44510 B16512.218;46043 B16512.186;46046 B16512.219;46143 B16512.187;46857 B16512.209;46962 B16512.188;46965 B16512.210;47103 B16512.189;44510 B16512.220;46043 B16512.190;46046 B16512.221;46143 B16512.191;46857 B16512.211;46962 B16512.192;46965 B16512.212;47103 B16512.193;46858 B16512.222;46963 B16512.194;46966 B16512.223;47104 B16512.195;47164 B16512.213;47196 B16512.196;47198 B16512.214;47230 B16512.197"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14409 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-99007) 67108864, degreeTerms% "14409 1;14413 -1;23450 -1;24115 -1;31994 -3;34639 -3;40269 -3;40867 -3;44720 -1;44779 -1;44107 -1;45085 -1;46044 -3;46144 -3;46964 -3;47105 -3;47197 -1;47231 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14413 B16512.215;23450 B16512.166;24115 B16512.167;31994 B16512.168;34639 B16512.169;31994 B16512.170;34639 B16512.171;40269 B16512.172;40867 B16512.173;31994 B16512.174;34639 B16512.175;40269 B16512.176;40867 B16512.177;40269 B16512.178;40867 B16512.179;44720 B16512.180;44779 B16512.181;44107 B16512.182;45085 B16512.183;46044 B16512.184;46144 B16512.185;46044 B16512.186;46144 B16512.187;46964 B16512.188;47105 B16512.189;46044 B16512.190;46144 B16512.191;46964 B16512.192;47105 B16512.193;46964 B16512.194;47105 B16512.195;47197 B16512.196;47231 B16512.197"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14409 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-839471) 67108864, degreeTerms% "14409 1;14412 -1;23453 -1;24115 -1;31997 -3;34639 -3;40272 -3;40867 -3;44722 -1;44779 -1;44117 -1;45085 -1;46047 -3;46144 -3;46967 -3;47105 -3;47199 -1;47231 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14412 B16512.215;23453 B16512.224;24115 B16512.167;31997 B16512.200;34639 B16512.169;31997 B16512.225;34639 B16512.171;40272 B16512.202;40867 B16512.173;31997 B16512.226;34639 B16512.175;40272 B16512.204;40867 B16512.177;40272 B16512.227;40867 B16512.179;44722 B16512.206;44779 B16512.181;44117 B16512.217;45085 B16512.183;46047 B16512.208;46144 B16512.185;46047 B16512.219;46144 B16512.187;46967 B16512.210;47105 B16512.189;46047 B16512.221;46144 B16512.191;46967 B16512.212;47105 B16512.193;46967 B16512.223;47105 B16512.195;47199 B16512.214;47231 B16512.197"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14409 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-49173) 8388608, degreeTerms% "14409 1;14411 -1;30852 -1;31994 -1;31997 -1;34639 -1;39804 -2;40269 -2;40272 -2;40867 -2;44575 -1;44720 -1;44722 -1;44779 -1;44501 -1;46044 -1;46047 -1;46144 -1;46859 -2;46964 -2;46967 -2;47105 -2;47165 -1;47197 -1;47199 -1;47231 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14411 B16512.198;30852 B16512.199;31994 B16512.168;31997 B16512.200;34639 B16512.169;39804 B16512.201;40269 B16512.172;40272 B16512.202;40867 B16512.173;39804 B16512.203;40269 B16512.176;40272 B16512.204;40867 B16512.177;44575 B16512.205;44720 B16512.180;44722 B16512.206;44779 B16512.181;44501 B16512.207;46044 B16512.184;46047 B16512.208;46144 B16512.185;46859 B16512.209;46964 B16512.188;46967 B16512.210;47105 B16512.189;46859 B16512.211;46964 B16512.192;46967 B16512.212;47105 B16512.193;47165 B16512.213;47197 B16512.196;47199 B16512.214;47231 B16512.197"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-49173) 8388608, degreeTerms% "14409 1;14411 -1;30852 -1;31994 -1;31997 -1;34639 -1;39804 -2;40269 -2;40272 -2;40867 -2;44575 -1;44720 -1;44722 -1;44779 -1;44501 -1;46044 -1;46047 -1;46144 -1;46859 -2;46964 -2;46967 -2;47105 -2;47165 -1;47197 -1;47199 -1;47231 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def row8 : WeightedRow := ⟨mkRat (-49173) 8388608, degreeTerms% "14409 1;14411 -1;30852 -1;31994 -1;31997 -1;34639 -1;39804 -2;40269 -2;40272 -2;40867 -2;44575 -1;44720 -1;44722 -1;44779 -1;44501 -1;46044 -1;46047 -1;46144 -1;46859 -2;46964 -2;46967 -2;47105 -2;47165 -1;47197 -1;47199 -1;47231 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14409 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-938087) 67108864, degreeTerms% "14409 1;14410 -1;43661 -1;44107 -1;44117 -1;45085 -1;44501 -3;46044 -3;46047 -3;46144 -3;46859 -3;46964 -3;46967 -3;47105 -3;47165 -1;47197 -1;47199 -1;47231 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14410 B16512.215;43661 B16512.216;44107 B16512.182;44117 B16512.217;45085 B16512.183;44501 B16512.207;46044 B16512.184;46047 B16512.208;46144 B16512.185;44501 B16512.218;46044 B16512.186;46047 B16512.219;46144 B16512.187;46859 B16512.209;46964 B16512.188;46967 B16512.210;47105 B16512.189;44501 B16512.220;46044 B16512.190;46047 B16512.221;46144 B16512.191;46859 B16512.211;46964 B16512.192;46967 B16512.212;47105 B16512.193;46859 B16512.222;46964 B16512.194;46967 B16512.223;47105 B16512.195;47165 B16512.213;47197 B16512.196;47199 B16512.214;47231 B16512.197"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14414 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-599955) 33554432, degreeTerms% "14414 1;14418 -1;23454 -1;24116 -1;31998 -2;34640 -2;40273 -1;40868 -1;32000 -1;34642 -1;40274 -2;40869 -2;44723 -1;44780 -1;44120 -1;45088 -1;46050 -2;46147 -2;46970 -1;47108 -1;46051 -1;46148 -1;46971 -2;47109 -2;47202 -1;47234 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14418 B16512.165;23454 B16512.166;24116 B16512.167;31998 B16512.168;34640 B16512.169;31998 B16512.170;34640 B16512.171;40273 B16512.172;40868 B16512.173;32000 B16512.174;34642 B16512.175;40274 B16512.176;40869 B16512.177;40274 B16512.178;40869 B16512.179;44723 B16512.180;44780 B16512.181;44120 B16512.182;45088 B16512.183;46050 B16512.184;46147 B16512.185;46050 B16512.186;46147 B16512.187;46970 B16512.188;47108 B16512.189;46051 B16512.190;46148 B16512.191;46971 B16512.192;47109 B16512.193;46971 B16512.194;47109 B16512.195;47202 B16512.196;47234 B16512.197"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-599955) 33554432, degreeTerms% "14414 1;14418 -1;23454 -1;24116 -1;31998 -2;34640 -2;40273 -1;40868 -1;32000 -1;34642 -1;40274 -2;40869 -2;44723 -1;44780 -1;44120 -1;45088 -1;46050 -2;46147 -2;46970 -1;47108 -1;46051 -1;46148 -1;46971 -2;47109 -2;47202 -1;47234 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14414 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-29623) 2097152, degreeTerms% "14414 1;14417 -1;30840 -1;31998 -2;34640 -1;39805 -1;40273 -2;40868 -1;39806 -1;40274 -2;40869 -1;44576 -1;44723 -2;44780 -1;44488 -1;46050 -2;46147 -1;46862 -1;46970 -2;47108 -1;46863 -1;46971 -2;47109 -1;47168 -1;47202 -2;47234 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14417 B16512.231;30840 B16512.199;31998 B16512.168;31998 B16512.200;34640 B16512.169;39805 B16512.201;40273 B16512.172;40273 B16512.202;40868 B16512.173;39806 B16512.203;40274 B16512.176;40274 B16512.204;40869 B16512.177;44576 B16512.205;44723 B16512.180;44723 B16512.206;44780 B16512.181;44488 B16512.207;46050 B16512.184;46050 B16512.208;46147 B16512.185;46862 B16512.209;46970 B16512.188;46970 B16512.210;47108 B16512.189;46863 B16512.211;46971 B16512.192;46971 B16512.212;47109 B16512.193;47168 B16512.213;47202 B16512.196;47202 B16512.214;47234 B16512.197"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-29623) 2097152, degreeTerms% "14414 1;14417 -1;30840 -1;31998 -2;34640 -1;39805 -1;40273 -2;40868 -1;39806 -1;40274 -2;40869 -1;44576 -1;44723 -2;44780 -1;44488 -1;46050 -2;46147 -1;46862 -1;46970 -2;47108 -1;46863 -1;46971 -2;47109 -1;47168 -1;47202 -2;47234 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14414 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-984899) 33554432, degreeTerms% "14414 1;14416 -1;30853 -1;32000 -2;34642 -1;39806 -2;40274 -4;40869 -2;44576 -1;44723 -2;44780 -1;44511 -1;46051 -2;46148 -1;46863 -2;46971 -4;47109 -2;47168 -1;47202 -2;47234 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14416 B16512.215;30853 B16512.232;32000 B16512.174;32000 B16512.226;34642 B16512.175;39806 B16512.203;40274 B16512.176;40274 B16512.204;40869 B16512.177;39806 B16512.230;40274 B16512.178;40274 B16512.227;40869 B16512.179;44576 B16512.205;44723 B16512.180;44723 B16512.206;44780 B16512.181;44511 B16512.220;46051 B16512.190;46051 B16512.221;46148 B16512.191;46863 B16512.211;46971 B16512.192;46971 B16512.212;47109 B16512.193;46863 B16512.222;46971 B16512.194;46971 B16512.223;47109 B16512.195;47168 B16512.213;47202 B16512.196;47202 B16512.214;47234 B16512.197"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14414 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-960761) 67108864, degreeTerms% "14414 1;14415 -1;43671 -1;44120 -2;45088 -1;44488 -2;46050 -4;46147 -2;46862 -1;46970 -2;47108 -1;44511 -1;46051 -2;46148 -1;46863 -2;46971 -4;47109 -2;47168 -1;47202 -2;47234 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14415 B16512.215;43671 B16512.216;44120 B16512.182;44120 B16512.217;45088 B16512.183;44488 B16512.207;46050 B16512.184;46050 B16512.208;46147 B16512.185;44488 B16512.218;46050 B16512.186;46050 B16512.219;46147 B16512.187;46862 B16512.209;46970 B16512.188;46970 B16512.210;47108 B16512.189;44511 B16512.220;46051 B16512.190;46051 B16512.221;46148 B16512.191;46863 B16512.211;46971 B16512.192;46971 B16512.212;47109 B16512.193;46863 B16512.222;46971 B16512.194;46971 B16512.223;47109 B16512.195;47168 B16512.213;47202 B16512.196;47202 B16512.214;47234 B16512.197"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows16608
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16624

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14419 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3109743) 33554432, degreeTerms% "14419 1;14424 -1;23455 -1;24117 -1;31990 -1;34643 -1;32001 -2;34654 -2;40276 -2;40870 -2;40290 -1;40881 -1;44725 -1;44781 -1;44121 -1;45097 -1;46040 -1;46161 -1;46062 -2;46171 -2;46983 -2;47122 -2;46997 -1;47136 -1;47203 -1;47235 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14424 B16512.215;23455 B16512.166;24117 B16512.167;31990 B16512.233;34643 B16512.169;32001 B16512.170;34654 B16512.171;40276 B16512.172;40870 B16512.173;32001 B16512.174;34654 B16512.175;40276 B16512.176;40870 B16512.177;40290 B16512.178;40881 B16512.179;44725 B16512.180;44781 B16512.181;44121 B16512.182;45097 B16512.183;46040 B16512.234;46161 B16512.185;46062 B16512.186;46171 B16512.187;46983 B16512.188;47122 B16512.189;46062 B16512.190;46171 B16512.191;46983 B16512.192;47122 B16512.193;46997 B16512.194;47136 B16512.195;47203 B16512.196;47235 B16512.197"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14419 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-6004959) 67108864, degreeTerms% "14419 1;14423 -1;23473 -1;24117 -1;32017 -1;34643 -1;32021 -2;34654 -2;40314 -2;40870 -2;40323 -1;40881 -1;44747 -1;44781 -1;44142 -1;45097 -1;46070 -1;46161 -1;46075 -2;46171 -2;47014 -2;47122 -2;47024 -1;47136 -1;47215 -1;47235 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14423 B16512.215;23473 B16512.224;24117 B16512.167;32017 B16512.200;34643 B16512.169;32021 B16512.225;34654 B16512.171;40314 B16512.202;40870 B16512.173;32021 B16512.226;34654 B16512.175;40314 B16512.204;40870 B16512.177;40323 B16512.227;40881 B16512.179;44747 B16512.206;44781 B16512.181;44142 B16512.217;45097 B16512.183;46070 B16512.208;46161 B16512.185;46075 B16512.219;46171 B16512.187;47014 B16512.210;47122 B16512.189;46075 B16512.221;46171 B16512.191;47014 B16512.212;47122 B16512.193;47024 B16512.223;47136 B16512.195;47215 B16512.214;47235 B16512.197"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14419 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1440073) 33554432, degreeTerms% "14419 1;14422 -1;30827 -1;31990 -1;32017 -1;34643 -1;39808 -2;40276 -2;40314 -2;40870 -2;44578 -1;44725 -1;44747 -1;44781 -1;44472 -1;46040 -1;46070 -1;46161 -1;46864 -2;46983 -2;47014 -2;47122 -2;47169 -1;47203 -1;47215 -1;47235 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14422 B16512.215;30827 B16512.199;31990 B16512.233;32017 B16512.200;34643 B16512.169;39808 B16512.201;40276 B16512.172;40314 B16512.202;40870 B16512.173;39808 B16512.203;40276 B16512.176;40314 B16512.204;40870 B16512.177;44578 B16512.205;44725 B16512.180;44747 B16512.206;44781 B16512.181;44472 B16512.207;46040 B16512.234;46070 B16512.208;46161 B16512.185;46864 B16512.209;46983 B16512.188;47014 B16512.210;47122 B16512.189;46864 B16512.211;46983 B16512.192;47014 B16512.212;47122 B16512.193;47169 B16512.213;47203 B16512.196;47215 B16512.214;47235 B16512.197"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14419 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2075425) 67108864, degreeTerms% "14419 1;14421 -1;30854 -1;32001 -1;32021 -1;34654 -1;39808 -1;40276 -1;40314 -1;40870 -1;39815 -1;40290 -1;40323 -1;40881 -1;44578 -1;44725 -1;44747 -1;44781 -1;44512 -1;46062 -1;46075 -1;46171 -1;46864 -1;46983 -1;47014 -1;47122 -1;46872 -1;46997 -1;47024 -1;47136 -1;47169 -1;47203 -1;47215 -1;47235 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14421 B16512.228;30854 B16512.229;32001 B16512.170;32021 B16512.225;34654 B16512.171;39808 B16512.201;40276 B16512.172;40314 B16512.202;40870 B16512.173;39815 B16512.230;40290 B16512.178;40323 B16512.227;40881 B16512.179;44578 B16512.205;44725 B16512.180;44747 B16512.206;44781 B16512.181;44512 B16512.218;46062 B16512.186;46075 B16512.219;46171 B16512.187;46864 B16512.209;46983 B16512.188;47014 B16512.210;47122 B16512.189;46872 B16512.222;46997 B16512.194;47024 B16512.223;47136 B16512.195;47169 B16512.213;47203 B16512.196;47215 B16512.214;47235 B16512.197"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2075425) 67108864, degreeTerms% "14419 1;14421 -1;30854 -1;32001 -1;32021 -1;34654 -1;39808 -1;40276 -1;40314 -1;40870 -1;39815 -1;40290 -1;40323 -1;40881 -1;44578 -1;44725 -1;44747 -1;44781 -1;44512 -1;46062 -1;46075 -1;46171 -1;46864 -1;46983 -1;47014 -1;47122 -1;46872 -1;46997 -1;47024 -1;47136 -1;47169 -1;47203 -1;47215 -1;47235 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14419 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1023777) 16777216, degreeTerms% "14419 1;14420 -1;43672 -1;44121 -1;44142 -1;45097 -1;44472 -1;46040 -1;46070 -1;46161 -1;44512 -2;46062 -2;46075 -2;46171 -2;46864 -2;46983 -2;47014 -2;47122 -2;46872 -1;46997 -1;47024 -1;47136 -1;47169 -1;47203 -1;47215 -1;47235 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14420 B16512.215;43672 B16512.216;44121 B16512.182;44142 B16512.217;45097 B16512.183;44472 B16512.207;46040 B16512.234;46070 B16512.208;46161 B16512.185;44512 B16512.218;46062 B16512.186;46075 B16512.219;46171 B16512.187;46864 B16512.209;46983 B16512.188;47014 B16512.210;47122 B16512.189;44512 B16512.220;46062 B16512.190;46075 B16512.221;46171 B16512.191;46864 B16512.211;46983 B16512.192;47014 B16512.212;47122 B16512.193;46872 B16512.222;46997 B16512.194;47024 B16512.223;47136 B16512.195;47169 B16512.213;47203 B16512.196;47215 B16512.214;47235 B16512.197"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14425 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2331429) 67108864, degreeTerms% "14425 1;14430 -1;23456 -1;24118 -1;31992 -2;34644 -2;40277 -1;40871 -1;32002 -1;34655 -1;40278 -2;40872 -2;44726 -1;44782 -1;44122 -1;45098 -1;46043 -2;46162 -2;46984 -1;47123 -1;46063 -1;46172 -1;46985 -2;47124 -2;47204 -1;47236 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14430 B16512.215;23456 B16512.166;24118 B16512.167;31992 B16512.233;34644 B16512.169;31992 B16512.235;34644 B16512.171;40277 B16512.172;40871 B16512.173;32002 B16512.174;34655 B16512.175;40278 B16512.176;40872 B16512.177;40278 B16512.178;40872 B16512.179;44726 B16512.180;44782 B16512.181;44122 B16512.182;45098 B16512.183;46043 B16512.234;46162 B16512.185;46043 B16512.236;46162 B16512.187;46984 B16512.188;47123 B16512.189;46063 B16512.190;46172 B16512.191;46985 B16512.192;47124 B16512.193;46985 B16512.194;47124 B16512.195;47204 B16512.196;47236 B16512.197"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14425 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1461981) 33554432, degreeTerms% "14425 1;14429 -1;23474 -1;24118 -1;32018 -2;34644 -2;40315 -1;40871 -1;32022 -1;34655 -1;40316 -2;40872 -2;44748 -1;44782 -1;44143 -1;45098 -1;46071 -2;46162 -2;47015 -1;47123 -1;46076 -1;46172 -1;47016 -2;47124 -2;47216 -1;47236 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14429 B16512.215;23474 B16512.224;24118 B16512.167;32018 B16512.200;34644 B16512.169;32018 B16512.225;34644 B16512.171;40315 B16512.202;40871 B16512.173;32022 B16512.226;34655 B16512.175;40316 B16512.204;40872 B16512.177;40316 B16512.227;40872 B16512.179;44748 B16512.206;44782 B16512.181;44143 B16512.217;45098 B16512.183;46071 B16512.208;46162 B16512.185;46071 B16512.219;46162 B16512.187;47015 B16512.210;47123 B16512.189;46076 B16512.221;46172 B16512.191;47016 B16512.212;47124 B16512.193;47016 B16512.223;47124 B16512.195;47216 B16512.214;47236 B16512.197"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14425 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1944383) 67108864, degreeTerms% "14425 1;14428 -1;30832 -1;31992 -1;32018 -1;34644 -1;39809 -1;40277 -1;40315 -1;40871 -1;39810 -1;40278 -1;40316 -1;40872 -1;44579 -1;44726 -1;44748 -1;44782 -1;44480 -1;46043 -1;46071 -1;46162 -1;46865 -1;46984 -1;47015 -1;47123 -1;46866 -1;46985 -1;47016 -1;47124 -1;47170 -1;47204 -1;47216 -1;47236 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14428 B16512.231;30832 B16512.199;31992 B16512.233;32018 B16512.200;34644 B16512.169;39809 B16512.201;40277 B16512.172;40315 B16512.202;40871 B16512.173;39810 B16512.203;40278 B16512.176;40316 B16512.204;40872 B16512.177;44579 B16512.205;44726 B16512.180;44748 B16512.206;44782 B16512.181;44480 B16512.207;46043 B16512.234;46071 B16512.208;46162 B16512.185;46865 B16512.209;46984 B16512.188;47015 B16512.210;47123 B16512.189;46866 B16512.211;46985 B16512.192;47016 B16512.212;47124 B16512.193;47170 B16512.213;47204 B16512.196;47216 B16512.214;47236 B16512.197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1944383) 67108864, degreeTerms% "14425 1;14428 -1;30832 -1;31992 -1;32018 -1;34644 -1;39809 -1;40277 -1;40315 -1;40871 -1;39810 -1;40278 -1;40316 -1;40872 -1;44579 -1;44726 -1;44748 -1;44782 -1;44480 -1;46043 -1;46071 -1;46162 -1;46865 -1;46984 -1;47015 -1;47123 -1;46866 -1;46985 -1;47016 -1;47124 -1;47170 -1;47204 -1;47216 -1;47236 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14425 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2887161) 67108864, degreeTerms% "14425 1;14427 -1;30855 -1;32002 -1;32022 -1;34655 -1;39810 -2;40278 -2;40316 -2;40872 -2;44579 -1;44726 -1;44748 -1;44782 -1;44513 -1;46063 -1;46076 -1;46172 -1;46866 -2;46985 -2;47016 -2;47124 -2;47170 -1;47204 -1;47216 -1;47236 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14427 B16512.215;30855 B16512.232;32002 B16512.174;32022 B16512.226;34655 B16512.175;39810 B16512.203;40278 B16512.176;40316 B16512.204;40872 B16512.177;39810 B16512.230;40278 B16512.178;40316 B16512.227;40872 B16512.179;44579 B16512.205;44726 B16512.180;44748 B16512.206;44782 B16512.181;44513 B16512.220;46063 B16512.190;46076 B16512.221;46172 B16512.191;46866 B16512.211;46985 B16512.192;47016 B16512.212;47124 B16512.193;46866 B16512.222;46985 B16512.194;47016 B16512.223;47124 B16512.195;47170 B16512.213;47204 B16512.196;47216 B16512.214;47236 B16512.197"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14425 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2061721) 67108864, degreeTerms% "14425 1;14426 -1;43673 -1;44122 -1;44143 -1;45098 -1;44480 -2;46043 -2;46071 -2;46162 -2;46865 -1;46984 -1;47015 -1;47123 -1;44513 -1;46063 -1;46076 -1;46172 -1;46866 -2;46985 -2;47016 -2;47124 -2;47170 -1;47204 -1;47216 -1;47236 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14426 B16512.215;43673 B16512.216;44122 B16512.182;44143 B16512.217;45098 B16512.183;44480 B16512.207;46043 B16512.234;46071 B16512.208;46162 B16512.185;44480 B16512.218;46043 B16512.236;46071 B16512.219;46162 B16512.187;46865 B16512.209;46984 B16512.188;47015 B16512.210;47123 B16512.189;44513 B16512.220;46063 B16512.190;46076 B16512.221;46172 B16512.191;46866 B16512.211;46985 B16512.192;47016 B16512.212;47124 B16512.193;46866 B16512.222;46985 B16512.194;47016 B16512.223;47124 B16512.195;47170 B16512.213;47204 B16512.196;47216 B16512.214;47236 B16512.197"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14431 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-80477) 8388608, degreeTerms% "14431 1;14436 -1;23457 -1;24119 -1;31993 -1;34646 -1;32003 -2;34657 -2;40280 -2;40873 -2;40292 -1;40883 -1;44728 -1;44783 -1;44108 -1;45090 -1;46041 -1;46163 -1;46053 -2;46173 -2;46986 -2;47125 -2;46998 -1;47137 -1;47205 -1;47237 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14436 B16512.215;23457 B16512.166;24119 B16512.167;31993 B16512.233;34646 B16512.169;32003 B16512.235;34657 B16512.171;40280 B16512.172;40873 B16512.173;32003 B16512.237;34657 B16512.175;40280 B16512.176;40873 B16512.177;40292 B16512.178;40883 B16512.179;44728 B16512.180;44783 B16512.181;44108 B16512.182;45090 B16512.183;46041 B16512.234;46163 B16512.185;46053 B16512.236;46173 B16512.187;46986 B16512.188;47125 B16512.189;46053 B16512.238;46173 B16512.191;46986 B16512.192;47125 B16512.193;46998 B16512.194;47137 B16512.195;47205 B16512.196;47237 B16512.197"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14431 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-569657) 67108864, degreeTerms% "14431 1;14435 -1;23475 -1;24119 -1;32019 -1;34646 -1;32023 -2;34657 -2;40317 -2;40873 -2;40324 -1;40883 -1;44749 -1;44783 -1;44137 -1;45090 -1;46072 -1;46163 -1;46077 -2;46173 -2;47017 -2;47125 -2;47025 -1;47137 -1;47217 -1;47237 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14435 B16512.215;23475 B16512.224;24119 B16512.167;32019 B16512.200;34646 B16512.169;32023 B16512.225;34657 B16512.171;40317 B16512.202;40873 B16512.173;32023 B16512.226;34657 B16512.175;40317 B16512.204;40873 B16512.177;40324 B16512.227;40883 B16512.179;44749 B16512.206;44783 B16512.181;44137 B16512.217;45090 B16512.183;46072 B16512.208;46163 B16512.185;46077 B16512.219;46173 B16512.187;47017 B16512.210;47125 B16512.189;46077 B16512.221;46173 B16512.191;47017 B16512.212;47125 B16512.193;47025 B16512.223;47137 B16512.195;47217 B16512.214;47237 B16512.197"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14431 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-451673) 67108864, degreeTerms% "14431 1;14434 -1;30833 -1;31993 -1;32019 -1;34646 -1;39811 -2;40280 -2;40317 -2;40873 -2;44580 -1;44728 -1;44749 -1;44783 -1;44476 -1;46041 -1;46072 -1;46163 -1;46867 -2;46986 -2;47017 -2;47125 -2;47171 -1;47205 -1;47217 -1;47237 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14434 B16512.215;30833 B16512.199;31993 B16512.233;32019 B16512.200;34646 B16512.169;39811 B16512.201;40280 B16512.172;40317 B16512.202;40873 B16512.173;39811 B16512.203;40280 B16512.176;40317 B16512.204;40873 B16512.177;44580 B16512.205;44728 B16512.180;44749 B16512.206;44783 B16512.181;44476 B16512.207;46041 B16512.234;46072 B16512.208;46163 B16512.185;46867 B16512.209;46986 B16512.188;47017 B16512.210;47125 B16512.189;46867 B16512.211;46986 B16512.192;47017 B16512.212;47125 B16512.193;47171 B16512.213;47205 B16512.196;47217 B16512.214;47237 B16512.197"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14431 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-474865) 33554432, degreeTerms% "14431 1;14433 -1;30856 -1;32003 -1;32023 -1;34657 -1;39811 -1;40280 -1;40317 -1;40873 -1;39816 -1;40292 -1;40324 -1;40883 -1;44580 -1;44728 -1;44749 -1;44783 -1;44502 -1;46053 -1;46077 -1;46173 -1;46867 -1;46986 -1;47017 -1;47125 -1;46873 -1;46998 -1;47025 -1;47137 -1;47171 -1;47205 -1;47217 -1;47237 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14433 B16512.228;30856 B16512.229;32003 B16512.235;32023 B16512.225;34657 B16512.171;39811 B16512.201;40280 B16512.172;40317 B16512.202;40873 B16512.173;39816 B16512.230;40292 B16512.178;40324 B16512.227;40883 B16512.179;44580 B16512.205;44728 B16512.180;44749 B16512.206;44783 B16512.181;44502 B16512.218;46053 B16512.236;46077 B16512.219;46173 B16512.187;46867 B16512.209;46986 B16512.188;47017 B16512.210;47125 B16512.189;46873 B16512.222;46998 B16512.194;47025 B16512.223;47137 B16512.195;47171 B16512.213;47205 B16512.196;47217 B16512.214;47237 B16512.197"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows16624
end
end
