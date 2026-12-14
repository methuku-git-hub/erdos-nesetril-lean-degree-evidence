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
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows17088
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P027
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070
public import ENReplay.Keys.P073
public import ENReplay.Keys.P074
public import ENReplay.Keys.P075
public import ENReplay.Keys.P076
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103
public import ENReplay.Keys.P065
public import ENReplay.Keys.P071
public import ENReplay.Keys.P077

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows17088

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14837 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-234157) 16777216, degreeTerms% "14837 1;14841 -1;27069 -1;30103 -1;33495 -1;36315 -1;38917 -1;41376 -1;41390 -1;42546 -1;34056 -1;36477 -1;41938 -1;42613 -1;45418 -1;45919 -1;46431 -1;46720 -1;39214 -1;41644 -1;45236 -1;45863 -1;45413 -1;46411 -1;45935 -1;46747 -1;42489 -1;43143 -1;46625 -1;46913 -1;47365 -1;47414 -1;47425 -1;47498 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14841 B17088.0;27069 B17088.1;30103 B17088.2;33495 B17088.3;36315 B17088.4;38917 B17088.5;41376 B17088.6;41390 B17088.7;42546 B17088.8;34056 B17088.9;36477 B17088.10;41938 B17088.11;42613 B17088.12;45418 B17088.13;45919 B17088.14;46431 B17088.15;46720 B17088.16;39214 B17088.17;41644 B17088.18;45236 B17088.19;45863 B17088.20;45413 B17088.21;46411 B17088.22;45935 B17088.23;46747 B17088.24;42489 B17088.25;43143 B17088.26;46625 B17088.27;46913 B17088.28;47365 B17088.29;47414 B17088.30;47425 B17088.31;47498 B17088.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14837 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1790239) 33554432, degreeTerms% "14837 1;14840 -1;27070 -1;33466 -1;30127 -1;36327 -1;38917 -1;41376 -1;41390 -1;42546 -1;39220 -1;45210 -1;41711 -1;45849 -1;45418 -1;45919 -1;46431 -1;46720 -1;34052 -1;41934 -1;36504 -1;42639 -1;45413 -1;46411 -1;45935 -1;46747 -1;42471 -1;46624 -1;43181 -1;46943 -1;47365 -1;47414 -1;47425 -1;47498 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14840 B17088.0;27070 B17088.33;33466 B17088.34;30127 B17088.35;36327 B17088.36;38917 B17088.5;41376 B17088.6;41390 B17088.7;42546 B17088.8;39220 B17088.37;45210 B17088.38;41711 B17088.39;45849 B17088.40;45418 B17088.13;45919 B17088.14;46431 B17088.15;46720 B17088.16;34052 B17088.41;41934 B17088.42;36504 B17088.43;42639 B17088.44;45413 B17088.21;46411 B17088.22;45935 B17088.23;46747 B17088.24;42471 B17088.45;46624 B17088.46;43181 B17088.47;46943 B17088.48;47365 B17088.29;47414 B17088.30;47425 B17088.31;47498 B17088.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14837 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-345395) 67108864, degreeTerms% "14837 1;14839 -1;30568 -1;33615 -1;37389 -1;41308 -1;34056 -1;36477 -1;41938 -1;42613 -1;39220 -1;45210 -1;41711 -1;45849 -1;45418 -1;45919 -1;46431 -1;46720 -1;37623 -1;42156 -1;42194 -1;46480 -1;42489 -1;43143 -1;46625 -1;46913 -1;42471 -1;46624 -1;43181 -1;46943 -1;47365 -1;47414 -1;47425 -1;47498 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14839 B17088.0;30568 B17088.49;33615 B17088.50;37389 B17088.51;41308 B17088.52;34056 B17088.9;36477 B17088.10;41938 B17088.11;42613 B17088.12;39220 B17088.37;45210 B17088.38;41711 B17088.39;45849 B17088.40;45418 B17088.13;45919 B17088.14;46431 B17088.15;46720 B17088.16;37623 B17088.53;42156 B17088.54;42194 B17088.55;46480 B17088.56;42489 B17088.25;43143 B17088.26;46625 B17088.27;46913 B17088.28;42471 B17088.45;46624 B17088.46;43181 B17088.47;46943 B17088.48;47365 B17088.29;47414 B17088.30;47425 B17088.31;47498 B17088.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14837 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-127633) 2097152, degreeTerms% "14837 1;14838 -1;30538 -1;37326 -1;33639 -1;41325 -1;39214 -1;41644 -1;45236 -1;45863 -1;34052 -1;41934 -1;36504 -1;42639 -1;45413 -1;46411 -1;45935 -1;46747 -1;37623 -1;42156 -1;42194 -1;46480 -1;42489 -1;43143 -1;46625 -1;46913 -1;42471 -1;46624 -1;43181 -1;46943 -1;47365 -1;47414 -1;47425 -1;47498 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14838 B17088.0;30538 B17088.57;37326 B17088.58;33639 B17088.59;41325 B17088.60;39214 B17088.17;41644 B17088.18;45236 B17088.19;45863 B17088.20;34052 B17088.41;41934 B17088.42;36504 B17088.43;42639 B17088.44;45413 B17088.21;46411 B17088.22;45935 B17088.23;46747 B17088.24;37623 B17088.53;42156 B17088.54;42194 B17088.55;46480 B17088.56;42489 B17088.25;43143 B17088.26;46625 B17088.27;46913 B17088.28;42471 B17088.45;46624 B17088.46;43181 B17088.47;46943 B17088.48;47365 B17088.29;47414 B17088.30;47425 B17088.31;47498 B17088.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14844 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-263583) 16777216, degreeTerms% "14844 1;14850 -1;26352 -1;30056 -1;30104 -1;36316 -1;33472 -1;36329 -1;41378 -1;42548 -1;33614 -1;41309 -1;36476 -1;42614 -1;45216 -1;45850 -1;45920 -1;46721 -1;37322 -1;41323 -1;41642 -1;45865 -1;41955 -1;42654 -1;46417 -1;46751 -1;42152 -1;46479 -1;43141 -1;46912 -1;46637 -1;46949 -1;47415 -1;47499 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14850 B17088.0;26352 B17088.61;30056 B17088.62;30104 B17088.2;36316 B17088.4;33472 B17088.34;36329 B17088.36;41378 B17088.6;42548 B17088.8;33614 B17088.50;41309 B17088.52;36476 B17088.10;42614 B17088.12;45216 B17088.38;45850 B17088.40;45920 B17088.14;46721 B17088.16;37322 B17088.58;41323 B17088.60;41642 B17088.18;45865 B17088.20;41955 B17088.42;42654 B17088.44;46417 B17088.22;46751 B17088.24;42152 B17088.54;46479 B17088.56;43141 B17088.26;46912 B17088.28;46637 B17088.46;46949 B17088.48;47415 B17088.30;47499 B17088.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14844 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1076533) 33554432, degreeTerms% "14844 1;14849 -1;26371 -1;30056 -1;33501 -1;36316 -1;30141 -1;36329 -1;41400 -1;42548 -1;37390 -1;41309 -1;41949 -1;42614 -1;41726 -1;45850 -1;46443 -1;46721 -1;33635 -1;41323 -1;45229 -1;45865 -1;36509 -1;42654 -1;45947 -1;46751 -1;42188 -1;46479 -1;46617 -1;46912 -1;43186 -1;46949 -1;47427 -1;47499 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14849 B17088.0;26371 B17088.63;30056 B17088.62;33501 B17088.3;36316 B17088.4;30141 B17088.35;36329 B17088.36;41400 B17088.64;42548 B17088.8;37390 B17088.51;41309 B17088.52;41949 B17088.65;42614 B17088.12;41726 B17088.39;45850 B17088.40;46443 B17088.66;46721 B17088.16;33635 B17088.59;41323 B17088.60;45229 B17088.19;45865 B17088.20;36509 B17088.43;42654 B17088.44;45947 B17088.23;46751 B17088.24;42188 B17088.55;46479 B17088.56;46617 B17088.67;46912 B17088.28;43186 B17088.47;46949 B17088.48;47427 B17088.68;47499 B17088.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14844 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-875107) 67108864, degreeTerms% "14844 1;14848 -1;27078 -1;30104 -1;33501 -1;36316 -1;38935 -1;41378 -1;41400 -1;42548 -1;34046 -1;36476 -1;41949 -1;42614 -1;45429 -1;45920 -1;46443 -1;46721 -1;39193 -1;41642 -1;45229 -1;45865 -1;45433 -1;46417 -1;45947 -1;46751 -1;42462 -1;43141 -1;46617 -1;46912 -1;47356 -1;47415 -1;47427 -1;47499 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14848 B17088.0;27078 B17088.1;30104 B17088.2;33501 B17088.3;36316 B17088.4;38935 B17088.5;41378 B17088.6;41400 B17088.64;42548 B17088.8;34046 B17088.9;36476 B17088.10;41949 B17088.65;42614 B17088.12;45429 B17088.13;45920 B17088.14;46443 B17088.66;46721 B17088.16;39193 B17088.17;41642 B17088.18;45229 B17088.19;45865 B17088.20;45433 B17088.21;46417 B17088.22;45947 B17088.23;46751 B17088.24;42462 B17088.25;43141 B17088.26;46617 B17088.67;46912 B17088.28;47356 B17088.69;47415 B17088.30;47427 B17088.68;47499 B17088.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14844 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1624679) 67108864, degreeTerms% "14844 1;14847 -1;27114 -1;33472 -1;30141 -1;36329 -1;38935 -1;41378 -1;41400 -1;42548 -1;39265 -1;45216 -1;41726 -1;45850 -1;45429 -1;45920 -1;46443 -1;46721 -1;34077 -1;41955 -1;36509 -1;42654 -1;45433 -1;46417 -1;45947 -1;46751 -1;42468 -1;46637 -1;43186 -1;46949 -1;47356 -1;47415 -1;47427 -1;47499 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14847 B17088.0;27114 B17088.33;33472 B17088.34;30141 B17088.35;36329 B17088.36;38935 B17088.5;41378 B17088.6;41400 B17088.64;42548 B17088.8;39265 B17088.37;45216 B17088.38;41726 B17088.39;45850 B17088.40;45429 B17088.13;45920 B17088.14;46443 B17088.66;46721 B17088.16;34077 B17088.41;41955 B17088.42;36509 B17088.43;42654 B17088.44;45433 B17088.21;46417 B17088.22;45947 B17088.23;46751 B17088.24;42468 B17088.45;46637 B17088.46;43186 B17088.47;46949 B17088.48;47356 B17088.69;47415 B17088.30;47427 B17088.68;47499 B17088.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14844 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-702889) 33554432, degreeTerms% "14844 1;14846 -1;30567 -1;33614 -1;37390 -1;41309 -1;34046 -1;36476 -1;41949 -1;42614 -1;39265 -1;45216 -1;41726 -1;45850 -1;45429 -1;45920 -1;46443 -1;46721 -1;37615 -1;42152 -1;42188 -1;46479 -1;42462 -1;43141 -1;46617 -1;46912 -1;42468 -1;46637 -1;43186 -1;46949 -1;47356 -1;47415 -1;47427 -1;47499 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14846 B17088.0;30567 B17088.49;33614 B17088.50;37390 B17088.51;41309 B17088.52;34046 B17088.9;36476 B17088.10;41949 B17088.65;42614 B17088.12;39265 B17088.37;45216 B17088.38;41726 B17088.39;45850 B17088.40;45429 B17088.13;45920 B17088.14;46443 B17088.66;46721 B17088.16;37615 B17088.53;42152 B17088.54;42188 B17088.55;46479 B17088.56;42462 B17088.25;43141 B17088.26;46617 B17088.67;46912 B17088.28;42468 B17088.45;46637 B17088.46;43186 B17088.47;46949 B17088.48;47356 B17088.69;47415 B17088.30;47427 B17088.68;47499 B17088.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14844 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-566133) 33554432, degreeTerms% "14844 1;14845 -1;30531 -1;37322 -1;33635 -1;41323 -1;39193 -1;41642 -1;45229 -1;45865 -1;34077 -1;41955 -1;36509 -1;42654 -1;45433 -1;46417 -1;45947 -1;46751 -1;37615 -1;42152 -1;42188 -1;46479 -1;42462 -1;43141 -1;46617 -1;46912 -1;42468 -1;46637 -1;43186 -1;46949 -1;47356 -1;47415 -1;47427 -1;47499 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14845 B17088.0;30531 B17088.57;37322 B17088.58;33635 B17088.59;41323 B17088.60;39193 B17088.17;41642 B17088.18;45229 B17088.19;45865 B17088.20;34077 B17088.41;41955 B17088.42;36509 B17088.43;42654 B17088.44;45433 B17088.21;46417 B17088.22;45947 B17088.23;46751 B17088.24;37615 B17088.53;42152 B17088.54;42188 B17088.55;46479 B17088.56;42462 B17088.25;43141 B17088.26;46617 B17088.67;46912 B17088.28;42468 B17088.45;46637 B17088.46;43186 B17088.47;46949 B17088.48;47356 B17088.69;47415 B17088.30;47427 B17088.68;47499 B17088.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14851 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-396759) 33554432, degreeTerms% "14851 1;14857 -1;26353 -1;30057 -1;30108 -1;36318 -1;33467 -1;36328 -1;41380 -1;42550 -1;33611 -1;41306 -1;36479 -1;42619 -1;45209 -1;45851 -1;45923 -1;46724 -1;37327 -1;41326 -1;41649 -1;45864 -1;41941 -1;42645 -1;46413 -1;46748 -1;42150 -1;46477 -1;43145 -1;46915 -1;46613 -1;46938 -1;47418 -1;47500 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14857 B17088.0;26353 B17088.61;30057 B17088.62;30108 B17088.2;36318 B17088.4;33467 B17088.34;36328 B17088.36;41380 B17088.6;42550 B17088.8;33611 B17088.50;41306 B17088.52;36479 B17088.10;42619 B17088.12;45209 B17088.38;45851 B17088.40;45923 B17088.14;46724 B17088.16;37327 B17088.58;41326 B17088.60;41649 B17088.18;45864 B17088.20;41941 B17088.42;42645 B17088.44;46413 B17088.22;46748 B17088.24;42150 B17088.54;46477 B17088.56;43145 B17088.26;46915 B17088.28;46613 B17088.46;46938 B17088.48;47418 B17088.30;47500 B17088.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14851 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1190945) 33554432, degreeTerms% "14851 1;14856 -1;26370 -1;30057 -1;33516 -1;36318 -1;30132 -1;36328 -1;41396 -1;42550 -1;37376 -1;41306 -1;41972 -1;42619 -1;41698 -1;45851 -1;46445 -1;46724 -1;33638 -1;41326 -1;45251 -1;45864 -1;36499 -1;42645 -1;45941 -1;46748 -1;42190 -1;46477 -1;46647 -1;46915 -1;43169 -1;46938 -1;47426 -1;47500 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14856 B17088.0;26370 B17088.63;30057 B17088.62;33516 B17088.3;36318 B17088.4;30132 B17088.35;36328 B17088.36;41396 B17088.7;42550 B17088.8;37376 B17088.51;41306 B17088.52;41972 B17088.65;42619 B17088.12;41698 B17088.39;45851 B17088.40;46445 B17088.66;46724 B17088.16;33638 B17088.59;41326 B17088.60;45251 B17088.19;45864 B17088.20;36499 B17088.43;42645 B17088.44;45941 B17088.23;46748 B17088.24;42190 B17088.55;46477 B17088.56;46647 B17088.27;46915 B17088.28;43169 B17088.47;46938 B17088.48;47426 B17088.68;47500 B17088.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14851 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-198827) 67108864, degreeTerms% "14851 1;14855 -1;27111 -1;30108 -1;33516 -1;36318 -1;38936 -1;41380 -1;41396 -1;42550 -1;34086 -1;36479 -1;41972 -1;42619 -1;45438 -1;45923 -1;46445 -1;46724 -1;39238 -1;41649 -1;45251 -1;45864 -1;45424 -1;46413 -1;45941 -1;46748 -1;42482 -1;43145 -1;46647 -1;46915 -1;47359 -1;47418 -1;47426 -1;47500 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14855 B17088.0;27111 B17088.1;30108 B17088.2;33516 B17088.3;36318 B17088.4;38936 B17088.70;41380 B17088.6;41396 B17088.7;42550 B17088.8;34086 B17088.9;36479 B17088.10;41972 B17088.65;42619 B17088.12;45438 B17088.13;45923 B17088.14;46445 B17088.66;46724 B17088.16;39238 B17088.17;41649 B17088.18;45251 B17088.19;45864 B17088.20;45424 B17088.21;46413 B17088.22;45941 B17088.23;46748 B17088.24;42482 B17088.71;43145 B17088.26;46647 B17088.27;46915 B17088.28;47359 B17088.72;47418 B17088.30;47426 B17088.68;47500 B17088.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14851 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2436977) 67108864, degreeTerms% "14851 1;14854 -1;27079 -1;33467 -1;30132 -1;36328 -1;38936 -1;41380 -1;41396 -1;42550 -1;39199 -1;45209 -1;41698 -1;45851 -1;45438 -1;45923 -1;46445 -1;46724 -1;34042 -1;41941 -1;36499 -1;42645 -1;45424 -1;46413 -1;45941 -1;46748 -1;42459 -1;46613 -1;43169 -1;46938 -1;47359 -1;47418 -1;47426 -1;47500 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14854 B17088.0;27079 B17088.33;33467 B17088.34;30132 B17088.35;36328 B17088.36;38936 B17088.70;41380 B17088.6;41396 B17088.7;42550 B17088.8;39199 B17088.37;45209 B17088.38;41698 B17088.39;45851 B17088.40;45438 B17088.13;45923 B17088.14;46445 B17088.66;46724 B17088.16;34042 B17088.41;41941 B17088.42;36499 B17088.43;42645 B17088.44;45424 B17088.21;46413 B17088.22;45941 B17088.23;46748 B17088.24;42459 B17088.73;46613 B17088.46;43169 B17088.47;46938 B17088.48;47359 B17088.72;47418 B17088.30;47426 B17088.68;47500 B17088.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14851 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-182043) 16777216, degreeTerms% "14851 1;14853 -1;30543 -1;33611 -1;37376 -1;41306 -1;34086 -1;36479 -1;41972 -1;42619 -1;39199 -1;45209 -1;41698 -1;45851 -1;45438 -1;45923 -1;46445 -1;46724 -1;37618 -1;42150 -1;42190 -1;46477 -1;42482 -1;43145 -1;46647 -1;46915 -1;42459 -1;46613 -1;43169 -1;46938 -1;47359 -1;47418 -1;47426 -1;47500 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14853 B17088.0;30543 B17088.49;33611 B17088.50;37376 B17088.51;41306 B17088.52;34086 B17088.9;36479 B17088.10;41972 B17088.65;42619 B17088.12;39199 B17088.37;45209 B17088.38;41698 B17088.39;45851 B17088.40;45438 B17088.13;45923 B17088.14;46445 B17088.66;46724 B17088.16;37618 B17088.53;42150 B17088.54;42190 B17088.55;46477 B17088.56;42482 B17088.71;43145 B17088.26;46647 B17088.27;46915 B17088.28;42459 B17088.73;46613 B17088.46;43169 B17088.47;46938 B17088.48;47359 B17088.72;47418 B17088.30;47426 B17088.68;47500 B17088.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14851 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1583979) 33554432, degreeTerms% "14851 1;14852 -1;30537 -1;37327 -1;33638 -1;41326 -1;39238 -1;41649 -1;45251 -1;45864 -1;34042 -1;41941 -1;36499 -1;42645 -1;45424 -1;46413 -1;45941 -1;46748 -1;37618 -1;42150 -1;42190 -1;46477 -1;42482 -1;43145 -1;46647 -1;46915 -1;42459 -1;46613 -1;43169 -1;46938 -1;47359 -1;47418 -1;47426 -1;47500 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14852 B17088.0;30537 B17088.57;37327 B17088.58;33638 B17088.59;41326 B17088.60;39238 B17088.17;41649 B17088.18;45251 B17088.19;45864 B17088.20;34042 B17088.41;41941 B17088.42;36499 B17088.43;42645 B17088.44;45424 B17088.21;46413 B17088.22;45941 B17088.23;46748 B17088.24;37618 B17088.53;42150 B17088.54;42190 B17088.55;46477 B17088.56;42482 B17088.71;43145 B17088.26;46647 B17088.27;46915 B17088.28;42459 B17088.73;46613 B17088.46;43169 B17088.47;46938 B17088.48;47359 B17088.72;47418 B17088.30;47426 B17088.68;47500 B17088.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows17088
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17104

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14858 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1758471) 67108864, degreeTerms% "14858 1;14861 -1;26376 -1;30063 -1;30124 -1;36336 -2;33490 -1;41384 -1;42551 -1;33659 -1;41352 -2;36502 -1;42637 -2;45234 -1;45873 -2;45932 -1;46765 -2;37391 -1;41707 -1;41932 -1;46426 -1;42222 -1;46507 -1;43180 -1;46942 -2;46622 -1;47423 -1;47501 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14861 B17088.74;26376 B17088.61;30063 B17088.62;30124 B17088.2;36336 B17088.4;33490 B17088.34;36336 B17088.36;41384 B17088.6;42551 B17088.8;33659 B17088.50;41352 B17088.52;36502 B17088.10;42637 B17088.12;45234 B17088.38;45873 B17088.40;45932 B17088.14;46765 B17088.16;37391 B17088.58;41352 B17088.60;41707 B17088.18;45873 B17088.20;41932 B17088.75;42637 B17088.44;46426 B17088.22;46765 B17088.24;42222 B17088.54;46507 B17088.56;43180 B17088.26;46942 B17088.28;46622 B17088.76;46942 B17088.48;47423 B17088.30;47501 B17088.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14858 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1758471) 67108864, degreeTerms% "14858 1;14861 -1;26376 -1;30063 -1;33490 -1;36336 -2;30124 -1;41384 -1;42551 -1;37391 -1;41352 -2;41932 -1;42637 -2;41707 -1;45873 -2;46426 -1;46765 -2;33659 -1;45234 -1;36502 -1;45932 -1;42222 -1;46507 -1;46622 -1;46942 -2;43180 -1;47423 -1;47501 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14861 B17088.74;26376 B17088.61;30063 B17088.62;30124 B17088.2;36336 B17088.4;33490 B17088.34;36336 B17088.36;41384 B17088.6;42551 B17088.8;33659 B17088.50;41352 B17088.52;36502 B17088.10;42637 B17088.12;45234 B17088.38;45873 B17088.40;45932 B17088.14;46765 B17088.16;37391 B17088.58;41352 B17088.60;41707 B17088.18;45873 B17088.20;41932 B17088.75;42637 B17088.44;46426 B17088.22;46765 B17088.24;42222 B17088.54;46507 B17088.56;43180 B17088.26;46942 B17088.28;46622 B17088.76;46942 B17088.48;47423 B17088.30;47501 B17088.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14858 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-639699) 33554432, degreeTerms% "14858 1;14860 -1;27063 -1;30124 -1;33490 -1;36336 -1;38911 -1;41384 -2;42551 -1;34049 -1;36502 -1;41932 -1;42637 -1;45407 -2;45932 -2;46426 -2;46765 -2;39212 -1;41707 -1;45234 -1;45873 -1;42487 -1;43180 -1;46622 -1;46942 -1;47362 -1;47423 -2;47501 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14860 B17088.74;27063 B17088.1;30124 B17088.2;33490 B17088.3;36336 B17088.4;38911 B17088.5;41384 B17088.6;41384 B17088.7;42551 B17088.8;34049 B17088.9;36502 B17088.10;41932 B17088.11;42637 B17088.12;45407 B17088.13;45932 B17088.14;46426 B17088.15;46765 B17088.16;39212 B17088.17;41707 B17088.18;45234 B17088.19;45873 B17088.20;45407 B17088.21;46426 B17088.22;45932 B17088.23;46765 B17088.24;42487 B17088.25;43180 B17088.26;46622 B17088.27;46942 B17088.28;47362 B17088.77;47423 B17088.30;47423 B17088.31;47501 B17088.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14858 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-639699) 33554432, degreeTerms% "14858 1;14860 -1;27063 -1;33490 -1;30124 -1;36336 -1;38911 -1;41384 -2;42551 -1;39212 -1;45234 -1;41707 -1;45873 -1;45407 -2;45932 -2;46426 -2;46765 -2;34049 -1;41932 -1;36502 -1;42637 -1;42487 -1;46622 -1;43180 -1;46942 -1;47362 -1;47423 -2;47501 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14860 B17088.74;27063 B17088.1;30124 B17088.2;33490 B17088.3;36336 B17088.4;38911 B17088.5;41384 B17088.6;41384 B17088.7;42551 B17088.8;34049 B17088.9;36502 B17088.10;41932 B17088.11;42637 B17088.12;45407 B17088.13;45932 B17088.14;46426 B17088.15;46765 B17088.16;39212 B17088.17;41707 B17088.18;45234 B17088.19;45873 B17088.20;45407 B17088.21;46426 B17088.22;45932 B17088.23;46765 B17088.24;42487 B17088.25;43180 B17088.26;46622 B17088.27;46942 B17088.28;47362 B17088.77;47423 B17088.30;47423 B17088.31;47501 B17088.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14858 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1509703) 67108864, degreeTerms% "14858 1;14859 -1;30582 -1;33659 -1;37391 -1;41352 -1;34049 -1;36502 -1;41932 -1;42637 -1;39212 -1;45234 -1;41707 -1;45873 -1;45407 -1;45932 -1;46426 -1;46765 -1;37644 -1;42222 -2;46507 -1;42487 -2;43180 -2;46622 -2;46942 -2;47362 -1;47423 -2;47501 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14859 B17088.74;30582 B17088.49;33659 B17088.50;37391 B17088.51;41352 B17088.52;34049 B17088.9;36502 B17088.10;41932 B17088.11;42637 B17088.12;39212 B17088.37;45234 B17088.38;41707 B17088.39;45873 B17088.40;45407 B17088.13;45932 B17088.14;46426 B17088.15;46765 B17088.16;37644 B17088.78;42222 B17088.54;42222 B17088.55;46507 B17088.56;42487 B17088.25;43180 B17088.26;46622 B17088.27;46942 B17088.28;42487 B17088.73;46622 B17088.76;43180 B17088.47;46942 B17088.48;47362 B17088.77;47423 B17088.30;47423 B17088.31;47501 B17088.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14858 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1509703) 67108864, degreeTerms% "14858 1;14859 -1;30582 -1;37391 -1;33659 -1;41352 -1;39212 -1;41707 -1;45234 -1;45873 -1;34049 -1;41932 -1;36502 -1;42637 -1;45407 -1;46426 -1;45932 -1;46765 -1;37644 -1;42222 -2;46507 -1;42487 -2;43180 -2;46622 -2;46942 -2;47362 -1;47423 -2;47501 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14859 B17088.74;30582 B17088.49;33659 B17088.50;37391 B17088.51;41352 B17088.52;34049 B17088.9;36502 B17088.10;41932 B17088.11;42637 B17088.12;39212 B17088.37;45234 B17088.38;41707 B17088.39;45873 B17088.40;45407 B17088.13;45932 B17088.14;46426 B17088.15;46765 B17088.16;37644 B17088.78;42222 B17088.54;42222 B17088.55;46507 B17088.56;42487 B17088.25;43180 B17088.26;46622 B17088.27;46942 B17088.28;42487 B17088.73;46622 B17088.76;43180 B17088.47;46942 B17088.48;47362 B17088.77;47423 B17088.30;47423 B17088.31;47501 B17088.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14862 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-120357) 4194304, degreeTerms% "14862 1;14868 -1;26377 -1;30064 -1;30125 -1;36337 -1;33496 -1;36338 -1;41386 -1;42553 -1;33657 -1;41353 -1;36498 -1;42638 -1;45240 -1;45874 -1;45934 -1;46766 -1;37377 -1;41347 -1;41694 -1;45875 -1;41937 -1;42643 -1;46432 -1;46769 -1;42212 -1;46506 -1;43168 -1;46937 -1;46626 -1;46944 -1;47424 -1;47502 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14868 B17088.0;26377 B17088.61;30064 B17088.62;30125 B17088.2;36337 B17088.4;33496 B17088.34;36338 B17088.36;41386 B17088.6;42553 B17088.8;33657 B17088.50;41353 B17088.52;36498 B17088.10;42638 B17088.12;45240 B17088.38;45874 B17088.40;45934 B17088.14;46766 B17088.16;37377 B17088.58;41347 B17088.60;41694 B17088.18;45875 B17088.20;41937 B17088.42;42643 B17088.44;46432 B17088.22;46769 B17088.24;42212 B17088.54;46506 B17088.79;43168 B17088.26;46937 B17088.28;46626 B17088.46;46944 B17088.48;47424 B17088.30;47502 B17088.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14862 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-380341) 33554432, degreeTerms% "14862 1;14867 -1;26378 -1;30064 -1;33491 -1;36337 -1;30129 -1;36338 -1;41388 -1;42553 -1;37392 -1;41353 -1;41933 -1;42638 -1;41712 -1;45874 -1;46428 -1;46766 -1;33645 -1;41347 -1;45227 -1;45875 -1;36505 -1;42643 -1;45937 -1;46769 -1;42201 -1;46506 -1;46611 -1;46937 -1;43182 -1;46944 -1;47427 -1;47502 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14867 B17088.0;26378 B17088.63;30064 B17088.62;33491 B17088.3;36337 B17088.4;30129 B17088.35;36338 B17088.36;41388 B17088.7;42553 B17088.8;37392 B17088.51;41353 B17088.52;41933 B17088.65;42638 B17088.12;41712 B17088.39;45874 B17088.40;46428 B17088.15;46766 B17088.16;33645 B17088.59;41347 B17088.60;45227 B17088.19;45875 B17088.20;36505 B17088.43;42643 B17088.44;45937 B17088.23;46769 B17088.24;42201 B17088.55;46506 B17088.79;46611 B17088.67;46937 B17088.28;43182 B17088.47;46944 B17088.48;47427 B17088.31;47502 B17088.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14862 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1629439) 67108864, degreeTerms% "14862 1;14866 -1;27064 -1;30125 -1;33491 -1;36337 -1;38913 -1;41386 -1;41388 -1;42553 -1;34039 -1;36498 -1;41933 -1;42638 -1;45409 -1;45934 -1;46428 -1;46766 -1;39191 -1;41694 -1;45227 -1;45875 -1;45411 -1;46432 -1;45937 -1;46769 -1;42457 -1;43168 -1;46611 -1;46937 -1;47356 -1;47424 -1;47427 -1;47502 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14866 B17088.0;27064 B17088.1;30125 B17088.2;33491 B17088.3;36337 B17088.4;38913 B17088.5;41386 B17088.6;41388 B17088.7;42553 B17088.8;34039 B17088.9;36498 B17088.10;41933 B17088.65;42638 B17088.12;45409 B17088.13;45934 B17088.14;46428 B17088.15;46766 B17088.16;39191 B17088.17;41694 B17088.18;45227 B17088.19;45875 B17088.20;45411 B17088.21;46432 B17088.22;45937 B17088.23;46769 B17088.24;42457 B17088.25;43168 B17088.26;46611 B17088.67;46937 B17088.28;47356 B17088.77;47424 B17088.30;47427 B17088.31;47502 B17088.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14862 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-474939) 16777216, degreeTerms% "14862 1;14865 -1;27072 -1;33496 -1;30129 -1;36338 -1;38913 -1;41386 -1;41388 -1;42553 -1;39221 -1;45240 -1;41712 -1;45874 -1;45409 -1;45934 -1;46428 -1;46766 -1;34053 -1;41937 -1;36505 -1;42643 -1;45411 -1;46432 -1;45937 -1;46769 -1;42480 -1;46626 -1;43182 -1;46944 -1;47356 -1;47424 -1;47427 -1;47502 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14865 B17088.0;27072 B17088.33;33496 B17088.34;30129 B17088.35;36338 B17088.36;38913 B17088.5;41386 B17088.6;41388 B17088.7;42553 B17088.8;39221 B17088.37;45240 B17088.38;41712 B17088.39;45874 B17088.40;45409 B17088.13;45934 B17088.14;46428 B17088.15;46766 B17088.16;34053 B17088.41;41937 B17088.42;36505 B17088.43;42643 B17088.44;45411 B17088.21;46432 B17088.22;45937 B17088.23;46769 B17088.24;42480 B17088.45;46626 B17088.46;43182 B17088.47;46944 B17088.48;47356 B17088.77;47424 B17088.30;47427 B17088.31;47502 B17088.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14862 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2349161) 67108864, degreeTerms% "14862 1;14864 -1;30580 -1;33657 -1;37392 -1;41353 -1;34039 -1;36498 -1;41933 -1;42638 -1;39221 -1;45240 -1;41712 -1;45874 -1;45409 -1;45934 -1;46428 -1;46766 -1;37631 -1;42212 -1;42201 -1;46506 -1;42457 -1;43168 -1;46611 -1;46937 -1;42480 -1;46626 -1;43182 -1;46944 -1;47356 -1;47424 -1;47427 -1;47502 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14864 B17088.0;30580 B17088.49;33657 B17088.50;37392 B17088.51;41353 B17088.52;34039 B17088.9;36498 B17088.10;41933 B17088.65;42638 B17088.12;39221 B17088.37;45240 B17088.38;41712 B17088.39;45874 B17088.40;45409 B17088.13;45934 B17088.14;46428 B17088.15;46766 B17088.16;37631 B17088.53;42212 B17088.54;42201 B17088.55;46506 B17088.79;42457 B17088.25;43168 B17088.26;46611 B17088.67;46937 B17088.28;42480 B17088.45;46626 B17088.46;43182 B17088.47;46944 B17088.48;47356 B17088.77;47424 B17088.30;47427 B17088.31;47502 B17088.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14862 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-438827) 16777216, degreeTerms% "14862 1;14863 -1;30547 -1;37377 -1;33645 -1;41347 -1;39191 -1;41694 -1;45227 -1;45875 -1;34053 -1;41937 -1;36505 -1;42643 -1;45411 -1;46432 -1;45937 -1;46769 -1;37631 -1;42212 -1;42201 -1;46506 -1;42457 -1;43168 -1;46611 -1;46937 -1;42480 -1;46626 -1;43182 -1;46944 -1;47356 -1;47424 -1;47427 -1;47502 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14863 B17088.0;30547 B17088.57;37377 B17088.58;33645 B17088.59;41347 B17088.60;39191 B17088.17;41694 B17088.18;45227 B17088.19;45875 B17088.20;34053 B17088.41;41937 B17088.42;36505 B17088.43;42643 B17088.44;45411 B17088.21;46432 B17088.22;45937 B17088.23;46769 B17088.24;37631 B17088.53;42212 B17088.54;42201 B17088.55;46506 B17088.79;42457 B17088.25;43168 B17088.26;46611 B17088.67;46937 B17088.28;42480 B17088.45;46626 B17088.46;43182 B17088.47;46944 B17088.48;47356 B17088.77;47424 B17088.30;47427 B17088.31;47502 B17088.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14869 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (36695) 16777216, degreeTerms% "14869 1;14875 -1;26379 -1;30065 -1;30130 -1;36339 -1;33517 -1;36342 -1;41392 -1;42558 -1;33656 -1;41354 -1;36497 -1;42644 -1;45261 -1;45877 -1;45940 -1;46770 -1;37373 -1;41345 -1;41692 -1;45880 -1;41969 -1;42664 -1;46447 -1;46779 -1;42208 -1;46504 -1;43166 -1;46936 -1;46651 -1;46953 -1;47428 -1;47503 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14875 B17088.0;26379 B17088.61;30065 B17088.62;30130 B17088.2;36339 B17088.4;33517 B17088.34;36342 B17088.36;41392 B17088.6;42558 B17088.8;33656 B17088.50;41354 B17088.52;36497 B17088.10;42644 B17088.12;45261 B17088.38;45877 B17088.40;45940 B17088.14;46770 B17088.16;37373 B17088.58;41345 B17088.60;41692 B17088.18;45880 B17088.20;41969 B17088.42;42664 B17088.44;46447 B17088.22;46779 B17088.24;42208 B17088.54;46504 B17088.79;43166 B17088.26;46936 B17088.28;46651 B17088.46;46953 B17088.48;47428 B17088.30;47503 B17088.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14869 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1193507) 67108864, degreeTerms% "14869 1;14874 -1;26381 -1;30065 -1;33497 -1;36339 -1;30144 -1;36342 -1;41398 -1;42558 -1;37393 -1;41354 -1;41939 -1;42644 -1;41727 -1;45877 -1;46442 -1;46770 -1;33641 -1;41345 -1;45226 -1;45880 -1;36511 -1;42664 -1;45952 -1;46779 -1;42195 -1;46504 -1;46609 -1;46936 -1;43189 -1;46953 -1;47431 -1;47503 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14874 B17088.0;26381 B17088.63;30065 B17088.62;33497 B17088.3;36339 B17088.4;30144 B17088.35;36342 B17088.36;41398 B17088.7;42558 B17088.8;37393 B17088.51;41354 B17088.52;41939 B17088.65;42644 B17088.12;41727 B17088.39;45877 B17088.40;46442 B17088.15;46770 B17088.16;33641 B17088.59;41345 B17088.60;45226 B17088.19;45880 B17088.20;36511 B17088.43;42664 B17088.44;45952 B17088.23;46779 B17088.24;42195 B17088.55;46504 B17088.79;46609 B17088.67;46936 B17088.28;43189 B17088.47;46953 B17088.48;47431 B17088.31;47503 B17088.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14869 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (295375) 67108864, degreeTerms% "14869 1;14873 -1;27073 -1;30130 -1;33497 -1;36339 -1;38929 -1;41392 -1;41398 -1;42558 -1;34038 -1;36497 -1;41939 -1;42644 -1;45420 -1;45940 -1;46442 -1;46770 -1;39189 -1;41692 -1;45226 -1;45880 -1;45431 -1;46447 -1;45952 -1;46779 -1;42454 -1;43166 -1;46609 -1;46936 -1;47354 -1;47428 -1;47431 -1;47503 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14873 B17088.0;27073 B17088.1;30130 B17088.2;33497 B17088.3;36339 B17088.4;38929 B17088.5;41392 B17088.6;41398 B17088.7;42558 B17088.8;34038 B17088.9;36497 B17088.10;41939 B17088.65;42644 B17088.12;45420 B17088.13;45940 B17088.14;46442 B17088.15;46770 B17088.16;39189 B17088.17;41692 B17088.18;45226 B17088.19;45880 B17088.20;45431 B17088.21;46447 B17088.22;45952 B17088.23;46779 B17088.24;42454 B17088.25;43166 B17088.26;46609 B17088.67;46936 B17088.28;47354 B17088.69;47428 B17088.30;47431 B17088.31;47503 B17088.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14869 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (40103) 4194304, degreeTerms% "14869 1;14872 -1;27117 -1;33517 -1;30144 -1;36342 -1;38929 -1;41392 -1;41398 -1;42558 -1;39266 -1;45261 -1;41727 -1;45877 -1;45420 -1;45940 -1;46442 -1;46770 -1;34083 -1;41969 -1;36511 -1;42664 -1;45431 -1;46447 -1;45952 -1;46779 -1;42478 -1;46651 -1;43189 -1;46953 -1;47354 -1;47428 -1;47431 -1;47503 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14872 B17088.0;27117 B17088.33;33517 B17088.34;30144 B17088.35;36342 B17088.36;38929 B17088.5;41392 B17088.6;41398 B17088.7;42558 B17088.8;39266 B17088.37;45261 B17088.38;41727 B17088.39;45877 B17088.40;45420 B17088.13;45940 B17088.14;46442 B17088.15;46770 B17088.16;34083 B17088.41;41969 B17088.42;36511 B17088.43;42664 B17088.44;45431 B17088.21;46447 B17088.22;45952 B17088.23;46779 B17088.24;42478 B17088.45;46651 B17088.46;43189 B17088.47;46953 B17088.48;47354 B17088.69;47428 B17088.30;47431 B17088.31;47503 B17088.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17104
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17120

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14869 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-4585) 8388608, degreeTerms% "14869 1;14871 -1;30579 -1;33656 -1;37393 -1;41354 -1;34038 -1;36497 -1;41939 -1;42644 -1;39266 -1;45261 -1;41727 -1;45877 -1;45420 -1;45940 -1;46442 -1;46770 -1;37624 -1;42208 -1;42195 -1;46504 -1;42454 -1;43166 -1;46609 -1;46936 -1;42478 -1;46651 -1;43189 -1;46953 -1;47354 -1;47428 -1;47431 -1;47503 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14871 B17088.0;30579 B17088.49;33656 B17088.50;37393 B17088.51;41354 B17088.52;34038 B17088.9;36497 B17088.10;41939 B17088.65;42644 B17088.12;39266 B17088.37;45261 B17088.38;41727 B17088.39;45877 B17088.40;45420 B17088.13;45940 B17088.14;46442 B17088.15;46770 B17088.16;37624 B17088.53;42208 B17088.54;42195 B17088.55;46504 B17088.79;42454 B17088.25;43166 B17088.26;46609 B17088.67;46936 B17088.28;42478 B17088.45;46651 B17088.46;43189 B17088.47;46953 B17088.48;47354 B17088.69;47428 B17088.30;47431 B17088.31;47503 B17088.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14869 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-147975) 16777216, degreeTerms% "14869 1;14870 -1;30540 -1;37373 -1;33641 -1;41345 -1;39189 -1;41692 -1;45226 -1;45880 -1;34083 -1;41969 -1;36511 -1;42664 -1;45431 -1;46447 -1;45952 -1;46779 -1;37624 -1;42208 -1;42195 -1;46504 -1;42454 -1;43166 -1;46609 -1;46936 -1;42478 -1;46651 -1;43189 -1;46953 -1;47354 -1;47428 -1;47431 -1;47503 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14870 B17088.0;30540 B17088.57;37373 B17088.58;33641 B17088.59;41345 B17088.60;39189 B17088.17;41692 B17088.18;45226 B17088.19;45880 B17088.20;34083 B17088.41;41969 B17088.42;36511 B17088.43;42664 B17088.44;45431 B17088.21;46447 B17088.22;45952 B17088.23;46779 B17088.24;37624 B17088.53;42208 B17088.54;42195 B17088.55;46504 B17088.79;42454 B17088.25;43166 B17088.26;46609 B17088.67;46936 B17088.28;42478 B17088.45;46651 B17088.46;43189 B17088.47;46953 B17088.48;47354 B17088.69;47428 B17088.30;47431 B17088.31;47503 B17088.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14876 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-873691) 67108864, degreeTerms% "14876 1;14879 -1;26380 -1;30066 -1;30134 -1;36341 -2;33502 -1;41394 -1;42559 -1;33644 -1;41348 -2;36500 -1;42649 -2;45233 -1;45878 -2;45943 -1;46773 -2;37378 -1;41699 -1;41946 -1;46444 -1;42197 -1;46505 -1;43170 -1;46939 -2;46615 -1;47430 -1;47504 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14879 B17088.74;26380 B17088.61;30066 B17088.62;30134 B17088.2;36341 B17088.4;33502 B17088.34;36341 B17088.36;41394 B17088.6;42559 B17088.8;33644 B17088.50;41348 B17088.52;36500 B17088.10;42649 B17088.12;45233 B17088.38;45878 B17088.40;45943 B17088.14;46773 B17088.16;37378 B17088.58;41348 B17088.60;41699 B17088.18;45878 B17088.20;41946 B17088.42;42649 B17088.44;46444 B17088.22;46773 B17088.24;42197 B17088.54;46505 B17088.56;43170 B17088.26;46939 B17088.28;46615 B17088.46;46939 B17088.48;47430 B17088.30;47504 B17088.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14876 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-873691) 67108864, degreeTerms% "14876 1;14879 -1;26380 -1;30066 -1;33502 -1;36341 -2;30134 -1;41394 -1;42559 -1;37378 -1;41348 -2;41946 -1;42649 -2;41699 -1;45878 -2;46444 -1;46773 -2;33644 -1;45233 -1;36500 -1;45943 -1;42197 -1;46505 -1;46615 -1;46939 -2;43170 -1;47430 -1;47504 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14879 B17088.74;26380 B17088.61;30066 B17088.62;30134 B17088.2;36341 B17088.4;33502 B17088.34;36341 B17088.36;41394 B17088.6;42559 B17088.8;33644 B17088.50;41348 B17088.52;36500 B17088.10;42649 B17088.12;45233 B17088.38;45878 B17088.40;45943 B17088.14;46773 B17088.16;37378 B17088.58;41348 B17088.60;41699 B17088.18;45878 B17088.20;41946 B17088.42;42649 B17088.44;46444 B17088.22;46773 B17088.24;42197 B17088.54;46505 B17088.56;43170 B17088.26;46939 B17088.28;46615 B17088.46;46939 B17088.48;47430 B17088.30;47504 B17088.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14876 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-465045) 33554432, degreeTerms% "14876 1;14878 -1;27081 -1;30134 -1;33502 -1;36341 -1;38931 -1;41394 -2;42559 -1;34043 -1;36500 -1;41946 -1;42649 -1;45422 -2;45943 -2;46444 -2;46773 -2;39200 -1;41699 -1;45233 -1;45878 -1;42461 -1;43170 -1;46615 -1;46939 -1;47358 -1;47430 -2;47504 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14878 B17088.74;27081 B17088.1;30134 B17088.2;33502 B17088.3;36341 B17088.4;38931 B17088.5;41394 B17088.6;41394 B17088.7;42559 B17088.8;34043 B17088.9;36500 B17088.10;41946 B17088.65;42649 B17088.12;45422 B17088.13;45943 B17088.14;46444 B17088.15;46773 B17088.16;39200 B17088.17;41699 B17088.18;45233 B17088.19;45878 B17088.20;45422 B17088.21;46444 B17088.22;45943 B17088.23;46773 B17088.24;42461 B17088.25;43170 B17088.26;46615 B17088.67;46939 B17088.28;47358 B17088.72;47430 B17088.30;47430 B17088.31;47504 B17088.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14876 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-465045) 33554432, degreeTerms% "14876 1;14878 -1;27081 -1;33502 -1;30134 -1;36341 -1;38931 -1;41394 -2;42559 -1;39200 -1;45233 -1;41699 -1;45878 -1;45422 -2;45943 -2;46444 -2;46773 -2;34043 -1;41946 -1;36500 -1;42649 -1;42461 -1;46615 -1;43170 -1;46939 -1;47358 -1;47430 -2;47504 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14878 B17088.74;27081 B17088.1;30134 B17088.2;33502 B17088.3;36341 B17088.4;38931 B17088.5;41394 B17088.6;41394 B17088.7;42559 B17088.8;34043 B17088.9;36500 B17088.10;41946 B17088.65;42649 B17088.12;45422 B17088.13;45943 B17088.14;46444 B17088.15;46773 B17088.16;39200 B17088.17;41699 B17088.18;45233 B17088.19;45878 B17088.20;45422 B17088.21;46444 B17088.22;45943 B17088.23;46773 B17088.24;42461 B17088.25;43170 B17088.26;46615 B17088.67;46939 B17088.28;47358 B17088.72;47430 B17088.30;47430 B17088.31;47504 B17088.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14876 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1153761) 67108864, degreeTerms% "14876 1;14877 -1;30546 -1;33644 -1;37378 -1;41348 -1;34043 -1;36500 -1;41946 -1;42649 -1;39200 -1;45233 -1;41699 -1;45878 -1;45422 -1;45943 -1;46444 -1;46773 -1;37626 -1;42197 -2;46505 -1;42461 -2;43170 -2;46615 -2;46939 -2;47358 -1;47430 -2;47504 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14877 B17088.74;30546 B17088.49;33644 B17088.50;37378 B17088.51;41348 B17088.52;34043 B17088.9;36500 B17088.10;41946 B17088.65;42649 B17088.12;39200 B17088.37;45233 B17088.38;41699 B17088.39;45878 B17088.40;45422 B17088.13;45943 B17088.14;46444 B17088.15;46773 B17088.16;37626 B17088.78;42197 B17088.54;42197 B17088.55;46505 B17088.56;42461 B17088.25;43170 B17088.26;46615 B17088.67;46939 B17088.28;42461 B17088.73;46615 B17088.46;43170 B17088.47;46939 B17088.48;47358 B17088.72;47430 B17088.30;47430 B17088.31;47504 B17088.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14876 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1153761) 67108864, degreeTerms% "14876 1;14877 -1;30546 -1;37378 -1;33644 -1;41348 -1;39200 -1;41699 -1;45233 -1;45878 -1;34043 -1;41946 -1;36500 -1;42649 -1;45422 -1;46444 -1;45943 -1;46773 -1;37626 -1;42197 -2;46505 -1;42461 -2;43170 -2;46615 -2;46939 -2;47358 -1;47430 -2;47504 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14877 B17088.74;30546 B17088.49;33644 B17088.50;37378 B17088.51;41348 B17088.52;34043 B17088.9;36500 B17088.10;41946 B17088.65;42649 B17088.12;39200 B17088.37;45233 B17088.38;41699 B17088.39;45878 B17088.40;45422 B17088.13;45943 B17088.14;46444 B17088.15;46773 B17088.16;37626 B17088.78;42197 B17088.54;42197 B17088.55;46505 B17088.56;42461 B17088.25;43170 B17088.26;46615 B17088.67;46939 B17088.28;42461 B17088.73;46615 B17088.46;43170 B17088.47;46939 B17088.48;47358 B17088.72;47430 B17088.30;47430 B17088.31;47504 B17088.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14880 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1837255) 67108864, degreeTerms% "14880 1;14886 -1;26382 -1;30145 -1;30158 -1;36343 -1;33753 -1;36515 -1;41412 -1;42665 -1;33765 -1;41404 -1;36536 -1;42680 -1;45262 -1;45956 -1;45968 -1;46780 -1;37449 -1;41728 -1;41767 -1;46040 -1;42283 -1;43193 -1;46508 -1;46960 -1;42296 -1;46523 -1;43223 -1;46983 -1;47336 -1;47432 -1;47448 -1;47560 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14886 B17088.80;26382 B17088.81;30145 B17088.82;30158 B17088.83;36343 B17088.84;33753 B17088.85;36515 B17088.86;41412 B17088.87;42665 B17088.88;33765 B17088.89;41404 B17088.90;36536 B17088.91;42680 B17088.92;45262 B17088.93;45956 B17088.94;45968 B17088.95;46780 B17088.96;37449 B17088.97;41728 B17088.98;41767 B17088.99;46040 B17088.100;42283 B17088.101;43193 B17088.102;46508 B17088.103;46960 B17088.104;42296 B17088.105;46523 B17088.106;43223 B17088.107;46983 B17088.108;47336 B17088.109;47432 B17088.110;47448 B17088.111;47560 B17088.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14880 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1460765) 67108864, degreeTerms% "14880 1;14885 -1;27118 -1;30145 -1;33983 -1;36343 -1;34195 -1;36515 -1;41975 -1;42665 -1;39045 -1;41404 -1;42007 -1;42680 -1;45456 -1;45956 -1;46574 -1;46780 -1;39358 -1;41728 -1;45369 -1;46040 -1;42560 -1;43193 -1;46660 -1;46960 -1;46235 -1;46523 -1;46735 -1;46983 -1;47366 -1;47432 -1;47505 -1;47560 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14885 B17088.80;27118 B17088.113;30145 B17088.82;33983 B17088.114;36343 B17088.84;34195 B17088.115;36515 B17088.86;41975 B17088.116;42665 B17088.88;39045 B17088.117;41404 B17088.90;42007 B17088.118;42680 B17088.92;45456 B17088.119;45956 B17088.94;46574 B17088.120;46780 B17088.96;39358 B17088.121;41728 B17088.98;45369 B17088.122;46040 B17088.100;42560 B17088.123;43193 B17088.102;46660 B17088.124;46960 B17088.104;46235 B17088.125;46523 B17088.106;46735 B17088.126;46983 B17088.108;47366 B17088.127;47432 B17088.110;47505 B17088.128;47560 B17088.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14880 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1642347) 67108864, degreeTerms% "14880 1;14884 -1;27168 -1;30158 -1;33983 -1;36343 -1;39108 -1;41412 -1;41975 -1;42665 -1;34276 -1;36536 -1;42007 -1;42680 -1;45516 -1;45968 -1;46574 -1;46780 -1;39426 -1;41767 -1;45369 -1;46040 -1;46225 -1;46508 -1;46660 -1;46960 -1;42655 -1;43223 -1;46735 -1;46983 -1;47389 -1;47448 -1;47505 -1;47560 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14884 B17088.80;27168 B17088.129;30158 B17088.83;33983 B17088.114;36343 B17088.84;39108 B17088.130;41412 B17088.87;41975 B17088.116;42665 B17088.88;34276 B17088.131;36536 B17088.91;42007 B17088.118;42680 B17088.92;45516 B17088.132;45968 B17088.95;46574 B17088.120;46780 B17088.96;39426 B17088.133;41767 B17088.99;45369 B17088.122;46040 B17088.100;46225 B17088.134;46508 B17088.103;46660 B17088.124;46960 B17088.104;42655 B17088.135;43223 B17088.107;46735 B17088.126;46983 B17088.108;47389 B17088.136;47448 B17088.111;47505 B17088.128;47560 B17088.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14880 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1472327) 67108864, degreeTerms% "14880 1;14883 -1;31059 -1;33753 -1;34195 -1;36515 -1;39108 -1;41412 -1;41975 -1;42665 -1;44216 -1;45262 -1;45456 -1;45956 -1;45516 -1;45968 -1;46574 -1;46780 -1;40080 -1;42283 -1;42560 -1;43193 -1;46225 -1;46508 -1;46660 -1;46960 -1;46656 -1;47336 -1;47366 -1;47432 -1;47389 -1;47448 -1;47505 -1;47560 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14883 B17088.80;31059 B17088.137;33753 B17088.85;34195 B17088.115;36515 B17088.86;39108 B17088.130;41412 B17088.87;41975 B17088.116;42665 B17088.88;44216 B17088.138;45262 B17088.93;45456 B17088.119;45956 B17088.94;45516 B17088.132;45968 B17088.95;46574 B17088.120;46780 B17088.96;40080 B17088.139;42283 B17088.101;42560 B17088.123;43193 B17088.102;46225 B17088.134;46508 B17088.103;46660 B17088.124;46960 B17088.104;46656 B17088.140;47336 B17088.109;47366 B17088.127;47432 B17088.110;47389 B17088.136;47448 B17088.111;47505 B17088.128;47560 B17088.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14880 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1433797) 67108864, degreeTerms% "14880 1;14882 -1;31067 -1;33765 -1;39045 -1;41404 -1;34276 -1;36536 -1;42007 -1;42680 -1;44216 -1;45262 -1;45456 -1;45956 -1;45516 -1;45968 -1;46574 -1;46780 -1;40085 -1;42296 -1;46235 -1;46523 -1;42655 -1;43223 -1;46735 -1;46983 -1;46656 -1;47336 -1;47366 -1;47432 -1;47389 -1;47448 -1;47505 -1;47560 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14882 B17088.80;31067 B17088.141;33765 B17088.89;39045 B17088.117;41404 B17088.90;34276 B17088.131;36536 B17088.91;42007 B17088.118;42680 B17088.92;44216 B17088.138;45262 B17088.93;45456 B17088.119;45956 B17088.94;45516 B17088.132;45968 B17088.95;46574 B17088.120;46780 B17088.96;40085 B17088.142;42296 B17088.105;46235 B17088.125;46523 B17088.106;42655 B17088.135;43223 B17088.107;46735 B17088.126;46983 B17088.108;46656 B17088.140;47336 B17088.109;47366 B17088.127;47432 B17088.110;47389 B17088.136;47448 B17088.111;47505 B17088.128;47560 B17088.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14880 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1326003) 67108864, degreeTerms% "14880 1;14881 -1;36842 -1;37449 -1;39358 -1;41728 -1;39426 -1;41767 -1;45369 -1;46040 -1;40080 -1;42283 -1;42560 -1;43193 -1;46225 -1;46508 -1;46660 -1;46960 -1;40085 -1;42296 -1;46235 -1;46523 -1;42655 -1;43223 -1;46735 -1;46983 -1;46656 -1;47336 -1;47366 -1;47432 -1;47389 -1;47448 -1;47505 -1;47560 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14881 B17088.80;36842 B17088.143;37449 B17088.97;39358 B17088.121;41728 B17088.98;39426 B17088.133;41767 B17088.99;45369 B17088.122;46040 B17088.100;40080 B17088.139;42283 B17088.101;42560 B17088.123;43193 B17088.102;46225 B17088.134;46508 B17088.103;46660 B17088.124;46960 B17088.104;40085 B17088.142;42296 B17088.105;46235 B17088.125;46523 B17088.106;42655 B17088.135;43223 B17088.107;46735 B17088.126;46983 B17088.108;46656 B17088.140;47336 B17088.109;47366 B17088.127;47432 B17088.110;47389 B17088.136;47448 B17088.111;47505 B17088.128;47560 B17088.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14887 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-263171) 16777216, degreeTerms% "14887 1;14891 -1;26383 -1;30146 -2;36344 -1;33754 -2;36517 -2;41405 -2;42666 -2;45263 -1;45957 -2;46781 -1;37451 -1;41731 -2;46042 -1;42285 -2;43196 -2;46510 -2;46962 -2;47338 -1;47435 -2;47561 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14891 B17088.80;26383 B17088.81;30146 B17088.82;30146 B17088.83;36344 B17088.84;33754 B17088.85;36517 B17088.86;41405 B17088.87;42666 B17088.88;33754 B17088.89;41405 B17088.90;36517 B17088.91;42666 B17088.92;45263 B17088.93;45957 B17088.94;45957 B17088.95;46781 B17088.96;37451 B17088.97;41731 B17088.98;41731 B17088.99;46042 B17088.100;42285 B17088.101;43196 B17088.102;46510 B17088.103;46962 B17088.104;42285 B17088.105;46510 B17088.106;43196 B17088.107;46962 B17088.108;47338 B17088.144;47435 B17088.110;47435 B17088.145;47561 B17088.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14887 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-75239) 8388608, degreeTerms% "14887 1;14890 -1;27123 -1;30146 -1;33987 -1;36344 -1;34204 -1;36517 -1;41980 -2;42666 -2;39052 -1;41405 -1;45461 -1;45957 -1;46575 -1;46781 -1;39366 -1;41731 -1;45372 -1;46042 -1;42570 -1;43196 -1;46666 -2;46962 -2;46226 -1;46510 -1;47368 -1;47435 -1;47506 -1;47561 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14890 B17088.146;27123 B17088.113;30146 B17088.82;33987 B17088.114;36344 B17088.84;34204 B17088.115;36517 B17088.86;41980 B17088.116;42666 B17088.88;39052 B17088.117;41405 B17088.90;41980 B17088.118;42666 B17088.92;45461 B17088.119;45957 B17088.94;46575 B17088.120;46781 B17088.96;39366 B17088.121;41731 B17088.98;45372 B17088.122;46042 B17088.100;42570 B17088.123;43196 B17088.102;46666 B17088.124;46962 B17088.104;46226 B17088.125;46510 B17088.106;46666 B17088.126;46962 B17088.108;47368 B17088.127;47435 B17088.110;47506 B17088.128;47561 B17088.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17120
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17136

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14887 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-75239) 8388608, degreeTerms% "14887 1;14890 -1;27123 -1;30146 -1;33987 -1;36344 -1;39052 -1;41405 -1;41980 -2;42666 -2;34204 -1;36517 -1;45461 -1;45957 -1;46575 -1;46781 -1;39366 -1;41731 -1;45372 -1;46042 -1;46226 -1;46510 -1;46666 -2;46962 -2;42570 -1;43196 -1;47368 -1;47435 -1;47506 -1;47561 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14890 B17088.146;27123 B17088.113;30146 B17088.82;33987 B17088.114;36344 B17088.84;34204 B17088.115;36517 B17088.86;41980 B17088.116;42666 B17088.88;39052 B17088.117;41405 B17088.90;41980 B17088.118;42666 B17088.92;45461 B17088.119;45957 B17088.94;46575 B17088.120;46781 B17088.96;39366 B17088.121;41731 B17088.98;45372 B17088.122;46042 B17088.100;42570 B17088.123;43196 B17088.102;46666 B17088.124;46962 B17088.104;46226 B17088.125;46510 B17088.106;46666 B17088.126;46962 B17088.108;47368 B17088.127;47435 B17088.110;47506 B17088.128;47561 B17088.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14887 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-456423) 67108864, degreeTerms% "14887 1;14889 -1;31060 -1;33754 -1;34204 -1;36517 -1;39052 -1;41405 -1;41980 -1;42666 -1;44217 -1;45263 -1;45461 -2;45957 -2;46575 -1;46781 -1;40081 -1;42285 -1;42570 -1;43196 -1;46226 -1;46510 -1;46666 -1;46962 -1;46657 -1;47338 -1;47368 -2;47435 -2;47506 -1;47561 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14889 B17088.146;31060 B17088.137;33754 B17088.85;34204 B17088.115;36517 B17088.86;39052 B17088.130;41405 B17088.87;41980 B17088.116;42666 B17088.88;44217 B17088.138;45263 B17088.93;45461 B17088.119;45957 B17088.94;45461 B17088.132;45957 B17088.95;46575 B17088.120;46781 B17088.96;40081 B17088.139;42285 B17088.101;42570 B17088.123;43196 B17088.102;46226 B17088.134;46510 B17088.103;46666 B17088.124;46962 B17088.104;46657 B17088.140;47338 B17088.144;47368 B17088.127;47435 B17088.110;47368 B17088.136;47435 B17088.145;47506 B17088.128;47561 B17088.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14887 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-456423) 67108864, degreeTerms% "14887 1;14889 -1;31060 -1;33754 -1;39052 -1;41405 -1;34204 -1;36517 -1;41980 -1;42666 -1;44217 -1;45263 -1;45461 -2;45957 -2;46575 -1;46781 -1;40081 -1;42285 -1;46226 -1;46510 -1;42570 -1;43196 -1;46666 -1;46962 -1;46657 -1;47338 -1;47368 -2;47435 -2;47506 -1;47561 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14889 B17088.146;31060 B17088.137;33754 B17088.85;34204 B17088.115;36517 B17088.86;39052 B17088.130;41405 B17088.87;41980 B17088.116;42666 B17088.88;44217 B17088.138;45263 B17088.93;45461 B17088.119;45957 B17088.94;45461 B17088.132;45957 B17088.95;46575 B17088.120;46781 B17088.96;40081 B17088.139;42285 B17088.101;42570 B17088.123;43196 B17088.102;46226 B17088.134;46510 B17088.103;46666 B17088.124;46962 B17088.104;46657 B17088.140;47338 B17088.144;47368 B17088.127;47435 B17088.110;47368 B17088.136;47435 B17088.145;47506 B17088.128;47561 B17088.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14887 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (145485) 67108864, degreeTerms% "14887 1;14888 -1;36844 -1;37451 -1;39366 -2;41731 -2;45372 -1;46042 -1;40081 -2;42285 -2;42570 -2;43196 -2;46226 -2;46510 -2;46666 -2;46962 -2;46657 -1;47338 -1;47368 -2;47435 -2;47506 -1;47561 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14888 B17088.80;36844 B17088.143;37451 B17088.97;39366 B17088.121;41731 B17088.98;39366 B17088.133;41731 B17088.99;45372 B17088.122;46042 B17088.100;40081 B17088.139;42285 B17088.101;42570 B17088.123;43196 B17088.102;46226 B17088.134;46510 B17088.103;46666 B17088.124;46962 B17088.104;40081 B17088.142;42285 B17088.105;46226 B17088.125;46510 B17088.106;42570 B17088.135;43196 B17088.107;46666 B17088.126;46962 B17088.108;46657 B17088.140;47338 B17088.144;47368 B17088.127;47435 B17088.110;47368 B17088.136;47435 B17088.145;47506 B17088.128;47561 B17088.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14892 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1182437) 67108864, degreeTerms% "14892 1;14898 -1;26384 -1;30147 -1;30160 -1;36345 -1;33741 -1;36516 -1;41413 -1;42667 -1;33767 -1;41406 -1;36538 -1;42683 -1;45264 -1;45958 -1;45970 -1;46783 -1;37450 -1;41730 -1;41768 -1;46041 -1;42275 -1;43194 -1;46509 -1;46961 -1;42297 -1;46525 -1;43225 -1;46986 -1;47337 -1;47434 -1;47450 -1;47562 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14898 B17088.80;26384 B17088.81;30147 B17088.82;30160 B17088.83;36345 B17088.84;33741 B17088.85;36516 B17088.86;41413 B17088.87;42667 B17088.88;33767 B17088.89;41406 B17088.90;36538 B17088.91;42683 B17088.92;45264 B17088.93;45958 B17088.94;45970 B17088.95;46783 B17088.96;37450 B17088.97;41730 B17088.98;41768 B17088.99;46041 B17088.100;42275 B17088.101;43194 B17088.102;46509 B17088.103;46961 B17088.104;42297 B17088.147;46525 B17088.106;43225 B17088.107;46986 B17088.108;47337 B17088.148;47434 B17088.110;47450 B17088.111;47562 B17088.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14892 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1480003) 67108864, degreeTerms% "14892 1;14897 -1;27124 -1;30147 -1;33991 -1;36345 -1;34200 -1;36516 -1;41981 -1;42667 -1;39053 -1;41406 -1;42009 -1;42683 -1;45462 -1;45958 -1;46576 -1;46783 -1;39365 -1;41730 -1;45377 -1;46041 -1;42565 -1;43194 -1;46665 -1;46961 -1;46237 -1;46525 -1;46737 -1;46986 -1;47367 -1;47434 -1;47507 -1;47562 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14897 B17088.80;27124 B17088.113;30147 B17088.82;33991 B17088.114;36345 B17088.84;34200 B17088.115;36516 B17088.86;41981 B17088.116;42667 B17088.88;39053 B17088.117;41406 B17088.90;42009 B17088.118;42683 B17088.92;45462 B17088.119;45958 B17088.94;46576 B17088.120;46783 B17088.96;39365 B17088.121;41730 B17088.98;45377 B17088.122;46041 B17088.100;42565 B17088.123;43194 B17088.102;46665 B17088.124;46961 B17088.104;46237 B17088.125;46525 B17088.106;46737 B17088.126;46986 B17088.108;47367 B17088.127;47434 B17088.110;47507 B17088.128;47562 B17088.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14892 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-95965) 4194304, degreeTerms% "14892 1;14896 -1;27170 -1;30160 -1;33991 -1;36345 -1;39090 -1;41413 -1;41981 -1;42667 -1;34278 -1;36538 -1;42009 -1;42683 -1;45518 -1;45970 -1;46576 -1;46783 -1;39427 -1;41768 -1;45377 -1;46041 -1;46203 -1;46509 -1;46665 -1;46961 -1;42656 -1;43225 -1;46737 -1;46986 -1;47391 -1;47450 -1;47507 -1;47562 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14896 B17088.80;27170 B17088.129;30160 B17088.83;33991 B17088.114;36345 B17088.84;39090 B17088.130;41413 B17088.87;41981 B17088.116;42667 B17088.88;34278 B17088.131;36538 B17088.91;42009 B17088.118;42683 B17088.92;45518 B17088.132;45970 B17088.95;46576 B17088.120;46783 B17088.96;39427 B17088.133;41768 B17088.99;45377 B17088.122;46041 B17088.100;46203 B17088.134;46509 B17088.103;46665 B17088.124;46961 B17088.104;42656 B17088.135;43225 B17088.107;46737 B17088.126;46986 B17088.108;47391 B17088.136;47450 B17088.111;47507 B17088.128;47562 B17088.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14892 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-531735) 33554432, degreeTerms% "14892 1;14895 -1;31021 -1;33741 -1;34200 -1;36516 -1;39090 -1;41413 -1;41981 -1;42667 -1;44192 -1;45264 -1;45462 -1;45958 -1;45518 -1;45970 -1;46576 -1;46783 -1;40012 -1;42275 -1;42565 -1;43194 -1;46203 -1;46509 -1;46665 -1;46961 -1;46641 -1;47337 -1;47367 -1;47434 -1;47391 -1;47450 -1;47507 -1;47562 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14895 B17088.80;31021 B17088.137;33741 B17088.85;34200 B17088.115;36516 B17088.86;39090 B17088.130;41413 B17088.87;41981 B17088.116;42667 B17088.88;44192 B17088.138;45264 B17088.93;45462 B17088.119;45958 B17088.94;45518 B17088.132;45970 B17088.95;46576 B17088.120;46783 B17088.96;40012 B17088.139;42275 B17088.101;42565 B17088.123;43194 B17088.102;46203 B17088.134;46509 B17088.103;46665 B17088.124;46961 B17088.104;46641 B17088.140;47337 B17088.148;47367 B17088.127;47434 B17088.110;47391 B17088.136;47450 B17088.111;47507 B17088.128;47562 B17088.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14892 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-256521) 16777216, degreeTerms% "14892 1;14894 -1;31069 -1;33767 -1;39053 -1;41406 -1;34278 -1;36538 -1;42009 -1;42683 -1;44192 -1;45264 -1;45462 -1;45958 -1;45518 -1;45970 -1;46576 -1;46783 -1;40086 -1;42297 -1;46237 -1;46525 -1;42656 -1;43225 -1;46737 -1;46986 -1;46641 -1;47337 -1;47367 -1;47434 -1;47391 -1;47450 -1;47507 -1;47562 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14894 B17088.80;31069 B17088.141;33767 B17088.89;39053 B17088.117;41406 B17088.90;34278 B17088.131;36538 B17088.91;42009 B17088.118;42683 B17088.92;44192 B17088.138;45264 B17088.93;45462 B17088.119;45958 B17088.94;45518 B17088.132;45970 B17088.95;46576 B17088.120;46783 B17088.96;40086 B17088.142;42297 B17088.147;46237 B17088.125;46525 B17088.106;42656 B17088.135;43225 B17088.107;46737 B17088.126;46986 B17088.108;46641 B17088.140;47337 B17088.148;47367 B17088.127;47434 B17088.110;47391 B17088.136;47450 B17088.111;47507 B17088.128;47562 B17088.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14892 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1144655) 67108864, degreeTerms% "14892 1;14893 -1;36843 -1;37450 -1;39365 -1;41730 -1;39427 -1;41768 -1;45377 -1;46041 -1;40012 -1;42275 -1;42565 -1;43194 -1;46203 -1;46509 -1;46665 -1;46961 -1;40086 -1;42297 -1;46237 -1;46525 -1;42656 -1;43225 -1;46737 -1;46986 -1;46641 -1;47337 -1;47367 -1;47434 -1;47391 -1;47450 -1;47507 -1;47562 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14893 B17088.80;36843 B17088.143;37450 B17088.97;39365 B17088.121;41730 B17088.98;39427 B17088.133;41768 B17088.99;45377 B17088.122;46041 B17088.100;40012 B17088.139;42275 B17088.101;42565 B17088.123;43194 B17088.102;46203 B17088.134;46509 B17088.103;46665 B17088.124;46961 B17088.104;40086 B17088.142;42297 B17088.147;46237 B17088.125;46525 B17088.106;42656 B17088.135;43225 B17088.107;46737 B17088.126;46986 B17088.108;46641 B17088.140;47337 B17088.148;47367 B17088.127;47434 B17088.110;47391 B17088.136;47450 B17088.111;47507 B17088.128;47562 B17088.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14899 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-849345) 67108864, degreeTerms% "14899 1;14905 -1;26385 -1;30148 -1;30159 -1;36346 -1;33756 -1;36519 -1;41414 -1;42669 -1;33742 -1;41405 -1;36527 -1;42681 -1;45265 -1;45959 -1;45969 -1;46784 -1;37452 -1;41732 -1;41756 -1;46044 -1;42287 -1;43197 -1;46513 -1;46964 -1;42276 -1;46510 -1;43206 -1;46973 -1;47339 -1;47437 -1;47449 -1;47563 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14905 B17088.80;26385 B17088.81;30148 B17088.82;30159 B17088.83;36346 B17088.84;33756 B17088.85;36519 B17088.86;41414 B17088.87;42669 B17088.88;33742 B17088.89;41405 B17088.149;36527 B17088.91;42681 B17088.92;45265 B17088.93;45959 B17088.94;45969 B17088.95;46784 B17088.96;37452 B17088.97;41732 B17088.98;41756 B17088.99;46044 B17088.100;42287 B17088.101;43197 B17088.102;46513 B17088.103;46964 B17088.104;42276 B17088.105;46510 B17088.150;43206 B17088.107;46973 B17088.108;47339 B17088.151;47437 B17088.110;47449 B17088.145;47563 B17088.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14899 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1037687) 67108864, degreeTerms% "14899 1;14904 -1;27125 -1;30148 -1;33992 -1;36346 -1;34206 -1;36519 -1;41982 -1;42669 -1;39049 -1;41405 -1;42008 -1;42681 -1;45463 -1;45959 -1;46577 -1;46784 -1;39367 -1;41732 -1;45378 -1;46044 -1;42571 -1;43197 -1;46668 -1;46964 -1;46204 -1;46510 -1;46726 -1;46973 -1;47370 -1;47437 -1;47508 -1;47563 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14904 B17088.80;27125 B17088.113;30148 B17088.82;33992 B17088.114;36346 B17088.84;34206 B17088.115;36519 B17088.86;41982 B17088.116;42669 B17088.88;39049 B17088.117;41405 B17088.149;42008 B17088.118;42681 B17088.92;45463 B17088.119;45959 B17088.94;46577 B17088.120;46784 B17088.96;39367 B17088.121;41732 B17088.98;45378 B17088.122;46044 B17088.100;42571 B17088.123;43197 B17088.102;46668 B17088.124;46964 B17088.104;46204 B17088.125;46510 B17088.150;46726 B17088.126;46973 B17088.108;47370 B17088.127;47437 B17088.110;47508 B17088.128;47563 B17088.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14899 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1135459) 67108864, degreeTerms% "14899 1;14903 -1;27169 -1;30159 -1;33992 -1;36346 -1;39109 -1;41414 -1;41982 -1;42669 -1;34254 -1;36527 -1;42008 -1;42681 -1;45517 -1;45969 -1;46577 -1;46784 -1;39422 -1;41756 -1;45378 -1;46044 -1;46228 -1;46513 -1;46668 -1;46964 -1;42625 -1;43206 -1;46726 -1;46973 -1;47376 -1;47449 -1;47508 -1;47563 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14903 B17088.80;27169 B17088.129;30159 B17088.83;33992 B17088.114;36346 B17088.84;39109 B17088.130;41414 B17088.87;41982 B17088.116;42669 B17088.88;34254 B17088.131;36527 B17088.91;42008 B17088.118;42681 B17088.92;45517 B17088.132;45969 B17088.95;46577 B17088.120;46784 B17088.96;39422 B17088.133;41756 B17088.99;45378 B17088.122;46044 B17088.100;46228 B17088.134;46513 B17088.103;46668 B17088.124;46964 B17088.104;42625 B17088.135;43206 B17088.107;46726 B17088.126;46973 B17088.108;47376 B17088.136;47449 B17088.145;47508 B17088.128;47563 B17088.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14899 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1075811) 67108864, degreeTerms% "14899 1;14902 -1;31062 -1;33756 -1;34206 -1;36519 -1;39109 -1;41414 -1;41982 -1;42669 -1;44193 -1;45265 -1;45463 -1;45959 -1;45517 -1;45969 -1;46577 -1;46784 -1;40082 -1;42287 -1;42571 -1;43197 -1;46228 -1;46513 -1;46668 -1;46964 -1;46642 -1;47339 -1;47370 -1;47437 -1;47376 -1;47449 -1;47508 -1;47563 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14902 B17088.80;31062 B17088.137;33756 B17088.85;34206 B17088.115;36519 B17088.86;39109 B17088.130;41414 B17088.87;41982 B17088.116;42669 B17088.88;44193 B17088.152;45265 B17088.93;45463 B17088.119;45959 B17088.94;45517 B17088.132;45969 B17088.95;46577 B17088.120;46784 B17088.96;40082 B17088.139;42287 B17088.101;42571 B17088.123;43197 B17088.102;46228 B17088.134;46513 B17088.103;46668 B17088.124;46964 B17088.104;46642 B17088.153;47339 B17088.151;47370 B17088.127;47437 B17088.110;47376 B17088.136;47449 B17088.145;47508 B17088.128;47563 B17088.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14899 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-139975) 8388608, degreeTerms% "14899 1;14901 -1;31022 -1;33742 -1;39049 -1;41405 -1;34254 -1;36527 -1;42008 -1;42681 -1;44193 -1;45265 -1;45463 -1;45959 -1;45517 -1;45969 -1;46577 -1;46784 -1;40013 -1;42276 -1;46204 -1;46510 -1;42625 -1;43206 -1;46726 -1;46973 -1;46642 -1;47339 -1;47370 -1;47437 -1;47376 -1;47449 -1;47508 -1;47563 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14901 B17088.80;31022 B17088.141;33742 B17088.89;39049 B17088.117;41405 B17088.149;34254 B17088.131;36527 B17088.91;42008 B17088.118;42681 B17088.92;44193 B17088.152;45265 B17088.93;45463 B17088.119;45959 B17088.94;45517 B17088.132;45969 B17088.95;46577 B17088.120;46784 B17088.96;40013 B17088.142;42276 B17088.105;46204 B17088.125;46510 B17088.150;42625 B17088.135;43206 B17088.107;46726 B17088.126;46973 B17088.108;46642 B17088.153;47339 B17088.151;47370 B17088.127;47437 B17088.110;47376 B17088.136;47449 B17088.145;47508 B17088.128;47563 B17088.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14899 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-498135) 33554432, degreeTerms% "14899 1;14900 -1;36845 -1;37452 -1;39367 -1;41732 -1;39422 -1;41756 -1;45378 -1;46044 -1;40082 -1;42287 -1;42571 -1;43197 -1;46228 -1;46513 -1;46668 -1;46964 -1;40013 -1;42276 -1;46204 -1;46510 -1;42625 -1;43206 -1;46726 -1;46973 -1;46642 -1;47339 -1;47370 -1;47437 -1;47376 -1;47449 -1;47508 -1;47563 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14900 B17088.80;36845 B17088.143;37452 B17088.97;39367 B17088.121;41732 B17088.98;39422 B17088.133;41756 B17088.99;45378 B17088.122;46044 B17088.100;40082 B17088.139;42287 B17088.101;42571 B17088.123;43197 B17088.102;46228 B17088.134;46513 B17088.103;46668 B17088.124;46964 B17088.104;40013 B17088.142;42276 B17088.105;46204 B17088.125;46510 B17088.150;42625 B17088.135;43206 B17088.107;46726 B17088.126;46973 B17088.108;46642 B17088.153;47339 B17088.151;47370 B17088.127;47437 B17088.110;47376 B17088.136;47449 B17088.145;47508 B17088.128;47563 B17088.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows17136
end
