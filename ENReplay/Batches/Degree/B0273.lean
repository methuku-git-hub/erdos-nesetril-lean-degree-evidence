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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows17472
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P027
public import ENReplay.Keys.P046
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P056
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P064
public import ENReplay.Keys.P066
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070
public import ENReplay.Keys.P073
public import ENReplay.Keys.P074
public import ENReplay.Keys.P075
public import ENReplay.Keys.P076
public import ENReplay.Keys.P077
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167
public import ENReplay.Keys.P028
public import ENReplay.Keys.P062
public import ENReplay.Keys.P065
public import ENReplay.Keys.P072

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows17472

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15244 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1469941) 67108864, degreeTerms% "15244 1;15248 -1;30598 -1;34168 -2;36623 -1;37573 -1;42009 -2;42818 -1;37710 -1;42525 -2;43307 -1;42954 -1;46737 -2;47090 -1;40412 -1;45518 -2;46131 -1;42957 -1;46741 -2;47092 -1;43129 -1;47391 -2;47544 -1;43550 -1;47653 -2;47705 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15248 B17472.0;30598 B17472.1;34168 B17472.2;34168 B17472.3;36623 B17472.4;37573 B17472.5;42009 B17472.6;42009 B17472.7;42818 B17472.8;37710 B17472.9;42525 B17472.10;42525 B17472.11;43307 B17472.12;42954 B17472.13;46737 B17472.14;46737 B17472.15;47090 B17472.16;40412 B17472.17;45518 B17472.18;45518 B17472.19;46131 B17472.20;42957 B17472.21;46741 B17472.22;46741 B17472.23;47092 B17472.24;43129 B17472.25;47391 B17472.26;47391 B17472.27;47544 B17472.28;43550 B17472.29;47653 B17472.30;47653 B17472.31;47705 B17472.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15244 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-382947) 33554432, degreeTerms% "15244 1;15247 -1;30603 -1;34173 -2;36624 -1;37573 -1;42009 -2;42818 -1;40425 -1;45539 -2;46130 -1;42954 -1;46737 -2;47090 -1;37713 -1;42531 -2;43308 -1;42957 -1;46741 -2;47092 -1;43141 -1;47415 -2;47547 -1;43550 -1;47653 -2;47705 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15247 B17472.0;30603 B17472.33;34173 B17472.34;34173 B17472.35;36624 B17472.36;37573 B17472.5;42009 B17472.6;42009 B17472.7;42818 B17472.8;40425 B17472.37;45539 B17472.38;45539 B17472.39;46130 B17472.40;42954 B17472.13;46737 B17472.14;46737 B17472.15;47090 B17472.16;37713 B17472.41;42531 B17472.42;42531 B17472.43;43308 B17472.44;42957 B17472.21;46741 B17472.22;46741 B17472.23;47092 B17472.24;43141 B17472.45;47415 B17472.46;47415 B17472.47;47547 B17472.48;43550 B17472.29;47653 B17472.30;47653 B17472.31;47705 B17472.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15244 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-42203) 4194304, degreeTerms% "15244 1;15246 -1;36897 -1;39603 -2;41862 -1;37710 -1;42525 -2;43307 -1;40425 -1;45539 -2;46130 -1;42954 -1;46737 -2;47090 -1;40631 -1;46441 -2;47319 -1;43129 -1;47391 -2;47544 -1;43141 -1;47415 -2;47547 -1;43550 -1;47653 -2;47705 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15246 B17472.0;36897 B17472.49;39603 B17472.50;39603 B17472.51;41862 B17472.52;37710 B17472.9;42525 B17472.10;42525 B17472.11;43307 B17472.12;40425 B17472.37;45539 B17472.38;45539 B17472.39;46130 B17472.40;42954 B17472.13;46737 B17472.14;46737 B17472.15;47090 B17472.16;40631 B17472.53;46441 B17472.54;46441 B17472.55;47319 B17472.56;43129 B17472.25;47391 B17472.26;47391 B17472.27;47544 B17472.28;43141 B17472.45;47415 B17472.46;47415 B17472.47;47547 B17472.48;43550 B17472.29;47653 B17472.30;47653 B17472.31;47705 B17472.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15244 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-378067) 67108864, degreeTerms% "15244 1;15245 -1;36878 -1;39582 -2;41863 -1;40412 -1;45518 -2;46131 -1;37713 -1;42531 -2;43308 -1;42957 -1;46741 -2;47092 -1;40631 -1;46441 -2;47319 -1;43129 -1;47391 -2;47544 -1;43141 -1;47415 -2;47547 -1;43550 -1;47653 -2;47705 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15245 B17472.0;36878 B17472.57;39582 B17472.58;39582 B17472.59;41863 B17472.60;40412 B17472.17;45518 B17472.18;45518 B17472.19;46131 B17472.20;37713 B17472.41;42531 B17472.42;42531 B17472.43;43308 B17472.44;42957 B17472.21;46741 B17472.22;46741 B17472.23;47092 B17472.24;40631 B17472.53;46441 B17472.54;46441 B17472.55;47319 B17472.56;43129 B17472.25;47391 B17472.26;47391 B17472.27;47544 B17472.28;43141 B17472.45;47415 B17472.46;47415 B17472.47;47547 B17472.48;43550 B17472.29;47653 B17472.30;47653 B17472.31;47705 B17472.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15250 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-167711) 8388608, degreeTerms% "15250 1;15255 -1;27237 -1;30264 -1;34174 -1;36625 -1;34194 -1;36628 -1;42020 -1;42823 -1;39604 -1;41865 -1;42535 -1;43310 -1;45560 -1;46133 -1;46752 -1;47094 -1;39577 -1;41861 -1;45516 -1;46136 -1;42554 -1;43312 -1;46774 -1;47099 -1;46435 -1;47318 -1;47389 -1;47548 -1;47428 -1;47551 -1;47654 -1;47706 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15255 B17472.61;27237 B17472.62;30264 B17472.63;34174 B17472.2;36625 B17472.4;34194 B17472.34;36628 B17472.36;42020 B17472.6;42823 B17472.8;39604 B17472.50;41865 B17472.52;42535 B17472.10;43310 B17472.12;45560 B17472.38;46133 B17472.40;46752 B17472.14;47094 B17472.16;39577 B17472.58;41861 B17472.64;45516 B17472.18;46136 B17472.20;42554 B17472.42;43312 B17472.44;46774 B17472.22;47099 B17472.24;46435 B17472.54;47318 B17472.65;47389 B17472.26;47548 B17472.28;47428 B17472.46;47551 B17472.48;47654 B17472.30;47706 B17472.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-167711) 8388608, degreeTerms% "15250 1;15255 -1;27237 -1;30264 -1;34174 -1;36625 -1;34194 -1;36628 -1;42020 -1;42823 -1;39604 -1;41865 -1;42535 -1;43310 -1;45560 -1;46133 -1;46752 -1;47094 -1;39577 -1;41861 -1;45516 -1;46136 -1;42554 -1;43312 -1;46774 -1;47099 -1;46435 -1;47318 -1;47389 -1;47548 -1;47428 -1;47551 -1;47654 -1;47706 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15250 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1143775) 67108864, degreeTerms% "15250 1;15254 -1;30604 -1;34174 -2;36625 -1;37588 -1;42020 -2;42823 -1;37717 -1;42535 -2;43310 -1;42963 -1;46752 -2;47094 -1;40411 -1;45516 -2;46136 -1;42991 -1;46774 -2;47099 -1;43128 -1;47389 -2;47548 -1;43553 -1;47654 -2;47706 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15254 B17472.0;30604 B17472.1;34174 B17472.2;34174 B17472.3;36625 B17472.4;37588 B17472.5;42020 B17472.6;42020 B17472.7;42823 B17472.8;37717 B17472.9;42535 B17472.10;42535 B17472.11;43310 B17472.12;42963 B17472.13;46752 B17472.14;46752 B17472.15;47094 B17472.16;40411 B17472.17;45516 B17472.18;45516 B17472.19;46136 B17472.20;42991 B17472.21;46774 B17472.22;46774 B17472.23;47099 B17472.24;43128 B17472.25;47389 B17472.26;47389 B17472.27;47548 B17472.28;43553 B17472.29;47654 B17472.30;47654 B17472.31;47706 B17472.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15250 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1010175) 67108864, degreeTerms% "15250 1;15253 -1;30630 -1;34194 -2;36628 -1;37588 -1;42020 -2;42823 -1;40457 -1;45560 -2;46133 -1;42963 -1;46752 -2;47094 -1;37738 -1;42554 -2;43312 -1;42991 -1;46774 -2;47099 -1;43166 -1;47428 -2;47551 -1;43553 -1;47654 -2;47706 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15253 B17472.0;30630 B17472.33;34194 B17472.34;34194 B17472.35;36628 B17472.36;37588 B17472.5;42020 B17472.6;42020 B17472.7;42823 B17472.8;40457 B17472.37;45560 B17472.38;45560 B17472.39;46133 B17472.40;42963 B17472.13;46752 B17472.14;46752 B17472.15;47094 B17472.16;37738 B17472.41;42554 B17472.42;42554 B17472.43;43312 B17472.44;42991 B17472.21;46774 B17472.22;46774 B17472.23;47099 B17472.24;43166 B17472.45;47428 B17472.46;47428 B17472.47;47551 B17472.48;43553 B17472.29;47654 B17472.30;47654 B17472.31;47706 B17472.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15250 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1445209) 67108864, degreeTerms% "15250 1;15252 -1;36900 -1;39604 -2;41865 -1;37717 -1;42535 -2;43310 -1;40457 -1;45560 -2;46133 -1;42963 -1;46752 -2;47094 -1;40625 -1;46435 -2;47318 -1;43128 -1;47389 -2;47548 -1;43166 -1;47428 -2;47551 -1;43553 -1;47654 -2;47706 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15252 B17472.0;36900 B17472.49;39604 B17472.50;39604 B17472.51;41865 B17472.52;37717 B17472.9;42535 B17472.10;42535 B17472.11;43310 B17472.12;40457 B17472.37;45560 B17472.38;45560 B17472.39;46133 B17472.40;42963 B17472.13;46752 B17472.14;46752 B17472.15;47094 B17472.16;40625 B17472.53;46435 B17472.54;46435 B17472.55;47318 B17472.65;43128 B17472.25;47389 B17472.26;47389 B17472.27;47548 B17472.28;43166 B17472.45;47428 B17472.46;47428 B17472.47;47551 B17472.48;43553 B17472.29;47654 B17472.30;47654 B17472.31;47706 B17472.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15250 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1451503) 67108864, degreeTerms% "15250 1;15251 -1;36875 -1;39577 -2;41861 -1;40411 -1;45516 -2;46136 -1;37738 -1;42554 -2;43312 -1;42991 -1;46774 -2;47099 -1;40625 -1;46435 -2;47318 -1;43128 -1;47389 -2;47548 -1;43166 -1;47428 -2;47551 -1;43553 -1;47654 -2;47706 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15251 B17472.0;36875 B17472.57;39577 B17472.58;39577 B17472.59;41861 B17472.64;40411 B17472.17;45516 B17472.18;45516 B17472.19;46136 B17472.20;37738 B17472.41;42554 B17472.42;42554 B17472.43;43312 B17472.44;42991 B17472.21;46774 B17472.22;46774 B17472.23;47099 B17472.24;40625 B17472.53;46435 B17472.54;46435 B17472.55;47318 B17472.65;43128 B17472.25;47389 B17472.26;47389 B17472.27;47548 B17472.28;43166 B17472.45;47428 B17472.46;47428 B17472.47;47551 B17472.48;43553 B17472.29;47654 B17472.30;47654 B17472.31;47706 B17472.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15256 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-325151) 33554432, degreeTerms% "15256 1;15259 -1;27238 -1;30265 -1;34179 -2;36627 -2;42022 -1;42824 -1;39583 -2;41864 -2;42540 -2;43311 -2;45524 -2;46134 -2;46756 -2;47096 -2;46437 -1;47320 -1;47397 -2;47550 -2;47655 -1;47707 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15259 B17472.66;27238 B17472.62;30265 B17472.63;34179 B17472.2;36627 B17472.4;34179 B17472.34;36627 B17472.36;42022 B17472.6;42824 B17472.8;39583 B17472.50;41864 B17472.67;42540 B17472.10;43311 B17472.12;45524 B17472.38;46134 B17472.40;46756 B17472.14;47096 B17472.16;39583 B17472.58;41864 B17472.64;45524 B17472.18;46134 B17472.20;42540 B17472.42;43311 B17472.44;46756 B17472.22;47096 B17472.24;46437 B17472.68;47320 B17472.69;47397 B17472.26;47550 B17472.28;47397 B17472.46;47550 B17472.48;47655 B17472.30;47707 B17472.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-325151) 33554432, degreeTerms% "15256 1;15259 -1;27238 -1;30265 -1;34179 -2;36627 -2;42022 -1;42824 -1;39583 -2;41864 -2;42540 -2;43311 -2;45524 -2;46134 -2;46756 -2;47096 -2;46437 -1;47320 -1;47397 -2;47550 -2;47655 -1;47707 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15256 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (173285) 67108864, degreeTerms% "15256 1;15258 -1;30609 -1;34179 -2;36627 -1;37590 -1;42022 -2;42824 -1;37720 -1;42540 -2;43311 -1;42966 -2;46756 -4;47096 -2;40417 -1;45524 -2;46134 -1;43132 -1;47397 -2;47550 -1;43555 -1;47655 -2;47707 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15258 B17472.70;30609 B17472.1;34179 B17472.2;34179 B17472.3;36627 B17472.4;37590 B17472.5;42022 B17472.6;42022 B17472.7;42824 B17472.8;37720 B17472.9;42540 B17472.10;42540 B17472.11;43311 B17472.12;42966 B17472.13;46756 B17472.14;46756 B17472.15;47096 B17472.16;40417 B17472.17;45524 B17472.18;45524 B17472.19;46134 B17472.20;42966 B17472.21;46756 B17472.22;46756 B17472.23;47096 B17472.24;43132 B17472.25;47397 B17472.26;47397 B17472.27;47550 B17472.28;43555 B17472.29;47655 B17472.30;47655 B17472.31;47707 B17472.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15256 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (173285) 67108864, degreeTerms% "15256 1;15258 -1;30609 -1;34179 -2;36627 -1;37590 -1;42022 -2;42824 -1;40417 -1;45524 -2;46134 -1;42966 -2;46756 -4;47096 -2;37720 -1;42540 -2;43311 -1;43132 -1;47397 -2;47550 -1;43555 -1;47655 -2;47707 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15258 B17472.70;30609 B17472.1;34179 B17472.2;34179 B17472.3;36627 B17472.4;37590 B17472.5;42022 B17472.6;42022 B17472.7;42824 B17472.8;37720 B17472.9;42540 B17472.10;42540 B17472.11;43311 B17472.12;42966 B17472.13;46756 B17472.14;46756 B17472.15;47096 B17472.16;40417 B17472.17;45524 B17472.18;45524 B17472.19;46134 B17472.20;42966 B17472.21;46756 B17472.22;46756 B17472.23;47096 B17472.24;43132 B17472.25;47397 B17472.26;47397 B17472.27;47550 B17472.28;43555 B17472.29;47655 B17472.30;47655 B17472.31;47707 B17472.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15256 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-509527) 67108864, degreeTerms% "15256 1;15257 -1;36879 -1;39583 -2;41864 -1;37720 -1;42540 -2;43311 -1;40417 -1;45524 -2;46134 -1;42966 -1;46756 -2;47096 -1;40628 -1;46437 -2;47320 -1;43132 -2;47397 -4;47550 -2;43555 -1;47655 -2;47707 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15257 B17472.70;36879 B17472.49;39583 B17472.50;39583 B17472.51;41864 B17472.67;37720 B17472.9;42540 B17472.10;42540 B17472.11;43311 B17472.12;40417 B17472.37;45524 B17472.38;45524 B17472.39;46134 B17472.40;42966 B17472.13;46756 B17472.14;46756 B17472.15;47096 B17472.16;40628 B17472.71;46437 B17472.68;46437 B17472.72;47320 B17472.69;43132 B17472.25;47397 B17472.26;47397 B17472.27;47550 B17472.28;43132 B17472.45;47397 B17472.46;47397 B17472.47;47550 B17472.48;43555 B17472.29;47655 B17472.30;47655 B17472.31;47707 B17472.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15256 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-509527) 67108864, degreeTerms% "15256 1;15257 -1;36879 -1;39583 -2;41864 -1;40417 -1;45524 -2;46134 -1;37720 -1;42540 -2;43311 -1;42966 -1;46756 -2;47096 -1;40628 -1;46437 -2;47320 -1;43132 -2;47397 -4;47550 -2;43555 -1;47655 -2;47707 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15257 B17472.70;36879 B17472.49;39583 B17472.50;39583 B17472.51;41864 B17472.67;37720 B17472.9;42540 B17472.10;42540 B17472.11;43311 B17472.12;40417 B17472.37;45524 B17472.38;45524 B17472.39;46134 B17472.40;42966 B17472.13;46756 B17472.14;46756 B17472.15;47096 B17472.16;40628 B17472.71;46437 B17472.68;46437 B17472.72;47320 B17472.69;43132 B17472.25;47397 B17472.26;47397 B17472.27;47550 B17472.28;43132 B17472.45;47397 B17472.46;47397 B17472.47;47550 B17472.48;43555 B17472.29;47655 B17472.30;47655 B17472.31;47707 B17472.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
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

end EN.Certificate.ReplayDegreeRows.Rows17472
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17488

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15260 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-232651) 16777216, degreeTerms% "15260 1;15263 -1;27239 -1;30266 -1;34300 -2;36629 -2;42032 -1;42825 -1;39710 -2;41867 -2;42680 -2;43314 -2;45561 -2;46140 -2;46780 -2;47101 -2;46523 -1;47321 -1;47432 -2;47552 -2;47656 -1;47708 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15263 B17472.73;27239 B17472.74;30266 B17472.75;34300 B17472.76;36629 B17472.77;34300 B17472.78;36629 B17472.79;42032 B17472.80;42825 B17472.81;39710 B17472.82;41867 B17472.83;42680 B17472.84;43314 B17472.85;45561 B17472.86;46140 B17472.87;46780 B17472.88;47101 B17472.89;39710 B17472.90;41867 B17472.91;45561 B17472.92;46140 B17472.93;42680 B17472.94;43314 B17472.95;46780 B17472.96;47101 B17472.97;46523 B17472.98;47321 B17472.99;47432 B17472.100;47552 B17472.101;47432 B17472.102;47552 B17472.103;47656 B17472.104;47708 B17472.105"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-232651) 16777216, degreeTerms% "15260 1;15263 -1;27239 -1;30266 -1;34300 -2;36629 -2;42032 -1;42825 -1;39710 -2;41867 -2;42680 -2;43314 -2;45561 -2;46140 -2;46780 -2;47101 -2;46523 -1;47321 -1;47432 -2;47552 -2;47656 -1;47708 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15260 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-302889) 16777216, degreeTerms% "15260 1;15262 -1;31129 -1;34300 -2;36629 -1;39886 -1;42032 -2;42825 -1;40256 -1;42680 -2;43314 -1;46298 -2;46780 -4;47101 -2;44281 -1;45561 -2;46140 -1;46956 -1;47432 -2;47552 -1;47607 -1;47656 -2;47708 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15262 B17472.106;31129 B17472.107;34300 B17472.76;34300 B17472.108;36629 B17472.77;39886 B17472.109;42032 B17472.80;42032 B17472.110;42825 B17472.81;40256 B17472.111;42680 B17472.84;42680 B17472.112;43314 B17472.85;46298 B17472.113;46780 B17472.88;46780 B17472.114;47101 B17472.89;44281 B17472.115;45561 B17472.92;45561 B17472.116;46140 B17472.93;46298 B17472.117;46780 B17472.96;46780 B17472.118;47101 B17472.97;46956 B17472.119;47432 B17472.100;47432 B17472.120;47552 B17472.101;47607 B17472.121;47656 B17472.104;47656 B17472.122;47708 B17472.105"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15260 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-302889) 16777216, degreeTerms% "15260 1;15262 -1;31129 -1;34300 -2;36629 -1;39886 -1;42032 -2;42825 -1;44281 -1;45561 -2;46140 -1;46298 -2;46780 -4;47101 -2;40256 -1;42680 -2;43314 -1;46956 -1;47432 -2;47552 -1;47607 -1;47656 -2;47708 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15262 B17472.106;31129 B17472.107;34300 B17472.76;34300 B17472.108;36629 B17472.77;39886 B17472.109;42032 B17472.80;42032 B17472.110;42825 B17472.81;40256 B17472.111;42680 B17472.84;42680 B17472.112;43314 B17472.85;46298 B17472.113;46780 B17472.88;46780 B17472.114;47101 B17472.89;44281 B17472.115;45561 B17472.92;45561 B17472.116;46140 B17472.93;46298 B17472.117;46780 B17472.96;46780 B17472.118;47101 B17472.97;46956 B17472.119;47432 B17472.100;47432 B17472.120;47552 B17472.101;47607 B17472.121;47656 B17472.104;47656 B17472.122;47708 B17472.105"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15260 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1001333) 67108864, degreeTerms% "15260 1;15261 -1;37952 -1;39710 -2;41867 -1;40256 -1;42680 -2;43314 -1;44281 -1;45561 -2;46140 -1;46298 -1;46780 -2;47101 -1;44626 -1;46523 -2;47321 -1;46956 -2;47432 -4;47552 -2;47607 -1;47656 -2;47708 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15261 B17472.106;37952 B17472.123;39710 B17472.82;39710 B17472.124;41867 B17472.83;40256 B17472.111;42680 B17472.84;42680 B17472.112;43314 B17472.85;44281 B17472.125;45561 B17472.86;45561 B17472.126;46140 B17472.87;46298 B17472.113;46780 B17472.88;46780 B17472.114;47101 B17472.89;44626 B17472.127;46523 B17472.98;46523 B17472.128;47321 B17472.99;46956 B17472.119;47432 B17472.100;47432 B17472.120;47552 B17472.101;46956 B17472.129;47432 B17472.102;47432 B17472.130;47552 B17472.103;47607 B17472.121;47656 B17472.104;47656 B17472.122;47708 B17472.105"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15260 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1001333) 67108864, degreeTerms% "15260 1;15261 -1;37952 -1;39710 -2;41867 -1;44281 -1;45561 -2;46140 -1;40256 -1;42680 -2;43314 -1;46298 -1;46780 -2;47101 -1;44626 -1;46523 -2;47321 -1;46956 -2;47432 -4;47552 -2;47607 -1;47656 -2;47708 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15261 B17472.106;37952 B17472.123;39710 B17472.82;39710 B17472.124;41867 B17472.83;40256 B17472.111;42680 B17472.84;42680 B17472.112;43314 B17472.85;44281 B17472.125;45561 B17472.86;45561 B17472.126;46140 B17472.87;46298 B17472.113;46780 B17472.88;46780 B17472.114;47101 B17472.89;44626 B17472.127;46523 B17472.98;46523 B17472.128;47321 B17472.99;46956 B17472.119;47432 B17472.100;47432 B17472.120;47552 B17472.101;46956 B17472.129;47432 B17472.102;47432 B17472.130;47552 B17472.103;47607 B17472.121;47656 B17472.104;47656 B17472.122;47708 B17472.105"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15264 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4135) 131072, degreeTerms% "15264 1;15270 -1;27240 -1;30267 -1;34287 -1;36630 -1;34301 -1;36631 -1;42033 -1;42826 -1;39711 -1;41868 -1;42666 -1;43315 -1;45562 -1;46141 -1;46781 -1;47102 -1;39712 -1;41869 -1;45563 -1;46142 -1;42682 -1;43317 -1;46782 -1;47103 -1;46524 -1;47322 -1;47433 -1;47553 -1;47436 -1;47554 -1;47658 -1;47710 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15270 B17472.131;27240 B17472.74;30267 B17472.75;34287 B17472.76;36630 B17472.77;34301 B17472.78;36631 B17472.79;42033 B17472.80;42826 B17472.81;39711 B17472.82;41868 B17472.83;42666 B17472.84;43315 B17472.85;45562 B17472.86;46141 B17472.87;46781 B17472.88;47102 B17472.89;39712 B17472.90;41869 B17472.91;45563 B17472.92;46142 B17472.93;42682 B17472.94;43317 B17472.95;46782 B17472.96;47103 B17472.97;46524 B17472.98;47322 B17472.132;47433 B17472.100;47553 B17472.101;47436 B17472.102;47554 B17472.133;47658 B17472.104;47710 B17472.105"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15264 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-406253) 16777216, degreeTerms% "15264 1;15269 -1;27243 -1;30267 -1;34305 -1;36630 -1;34309 -1;36631 -1;42036 -1;42826 -1;39718 -1;41868 -1;42685 -1;43315 -1;45567 -1;46141 -1;46786 -1;47102 -1;39719 -1;41869 -1;45568 -1;46142 -1;42690 -1;43317 -1;46787 -1;47103 -1;46529 -1;47322 -1;47438 -1;47553 -1;47440 -1;47554 -1;47660 -1;47710 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15269 B17472.131;27243 B17472.134;30267 B17472.75;34305 B17472.108;36630 B17472.77;34309 B17472.135;36631 B17472.79;42036 B17472.110;42826 B17472.81;39718 B17472.124;41868 B17472.83;42685 B17472.112;43315 B17472.85;45567 B17472.126;46141 B17472.87;46786 B17472.114;47102 B17472.89;39719 B17472.136;41869 B17472.91;45568 B17472.116;46142 B17472.93;42690 B17472.137;43317 B17472.95;46787 B17472.118;47103 B17472.97;46529 B17472.128;47322 B17472.132;47438 B17472.120;47553 B17472.101;47440 B17472.130;47554 B17472.133;47660 B17472.122;47710 B17472.105"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15264 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2027107) 67108864, degreeTerms% "15264 1;15268 -1;31100 -1;34287 -1;34305 -1;36630 -1;39869 -1;42033 -1;42036 -1;42826 -1;40209 -1;42666 -1;42685 -1;43315 -1;46261 -1;46781 -1;46786 -1;47102 -1;44246 -1;45563 -1;45568 -1;46142 -1;46299 -1;46782 -1;46787 -1;47103 -1;46906 -1;47433 -1;47438 -1;47553 -1;47608 -1;47658 -1;47660 -1;47710 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15268 B17472.131;31100 B17472.107;34287 B17472.76;34305 B17472.108;36630 B17472.77;39869 B17472.109;42033 B17472.80;42036 B17472.110;42826 B17472.81;40209 B17472.111;42666 B17472.84;42685 B17472.112;43315 B17472.85;46261 B17472.113;46781 B17472.88;46786 B17472.114;47102 B17472.89;44246 B17472.115;45563 B17472.92;45568 B17472.116;46142 B17472.93;46299 B17472.117;46782 B17472.96;46787 B17472.118;47103 B17472.97;46906 B17472.119;47433 B17472.100;47438 B17472.120;47553 B17472.101;47608 B17472.121;47658 B17472.104;47660 B17472.122;47710 B17472.105"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15264 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-799537) 33554432, degreeTerms% "15264 1;15267 -1;31130 -1;34301 -1;34309 -1;36631 -1;39869 -1;42033 -1;42036 -1;42826 -1;44282 -1;45562 -1;45567 -1;46141 -1;46261 -1;46781 -1;46786 -1;47102 -1;40257 -1;42682 -1;42690 -1;43317 -1;46299 -1;46782 -1;46787 -1;47103 -1;46957 -1;47436 -1;47440 -1;47554 -1;47608 -1;47658 -1;47660 -1;47710 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15267 B17472.131;31130 B17472.138;34301 B17472.78;34309 B17472.135;36631 B17472.79;39869 B17472.109;42033 B17472.80;42036 B17472.110;42826 B17472.81;44282 B17472.125;45562 B17472.86;45567 B17472.126;46141 B17472.87;46261 B17472.113;46781 B17472.88;46786 B17472.114;47102 B17472.89;40257 B17472.139;42682 B17472.94;42690 B17472.137;43317 B17472.95;46299 B17472.117;46782 B17472.96;46787 B17472.118;47103 B17472.97;46957 B17472.129;47436 B17472.102;47440 B17472.130;47554 B17472.133;47608 B17472.121;47658 B17472.104;47660 B17472.122;47710 B17472.105"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15264 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1225019) 67108864, degreeTerms% "15264 1;15266 -1;37953 -1;39711 -1;39718 -1;41868 -1;40209 -1;42666 -1;42685 -1;43315 -1;44282 -1;45562 -1;45567 -1;46141 -1;46261 -1;46781 -1;46786 -1;47102 -1;44627 -1;46524 -1;46529 -1;47322 -1;46906 -1;47433 -1;47438 -1;47553 -1;46957 -1;47436 -1;47440 -1;47554 -1;47608 -1;47658 -1;47660 -1;47710 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15266 B17472.131;37953 B17472.123;39711 B17472.82;39718 B17472.124;41868 B17472.83;40209 B17472.111;42666 B17472.84;42685 B17472.112;43315 B17472.85;44282 B17472.125;45562 B17472.86;45567 B17472.126;46141 B17472.87;46261 B17472.113;46781 B17472.88;46786 B17472.114;47102 B17472.89;44627 B17472.127;46524 B17472.98;46529 B17472.128;47322 B17472.132;46906 B17472.119;47433 B17472.100;47438 B17472.120;47553 B17472.101;46957 B17472.129;47436 B17472.102;47440 B17472.130;47554 B17472.133;47608 B17472.121;47658 B17472.104;47660 B17472.122;47710 B17472.105"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15264 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-871085) 33554432, degreeTerms% "15264 1;15265 -1;37954 -1;39712 -1;39719 -1;41869 -1;44246 -1;45563 -1;45568 -1;46142 -1;40257 -1;42682 -1;42690 -1;43317 -1;46299 -1;46782 -1;46787 -1;47103 -1;44627 -1;46524 -1;46529 -1;47322 -1;46906 -1;47433 -1;47438 -1;47553 -1;46957 -1;47436 -1;47440 -1;47554 -1;47608 -1;47658 -1;47660 -1;47710 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15265 B17472.131;37954 B17472.140;39712 B17472.90;39719 B17472.136;41869 B17472.91;44246 B17472.115;45563 B17472.92;45568 B17472.116;46142 B17472.93;40257 B17472.139;42682 B17472.94;42690 B17472.137;43317 B17472.95;46299 B17472.117;46782 B17472.96;46787 B17472.118;47103 B17472.97;44627 B17472.127;46524 B17472.98;46529 B17472.128;47322 B17472.132;46906 B17472.119;47433 B17472.100;47438 B17472.120;47553 B17472.101;46957 B17472.129;47436 B17472.102;47440 B17472.130;47554 B17472.133;47608 B17472.121;47658 B17472.104;47660 B17472.122;47710 B17472.105"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15271 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-990975) 67108864, degreeTerms% "15271 1;15277 -1;27241 -1;30268 -1;34302 -1;36632 -1;34303 -1;36633 -1;42035 -1;42828 -1;39697 -1;41868 -1;42681 -1;43316 -1;45564 -1;46143 -1;46784 -1;47104 -1;39713 -1;41870 -1;45566 -1;46144 -1;42684 -1;43318 -1;46785 -1;47105 -1;46510 -1;47322 -1;47435 -1;47554 -1;47437 -1;47555 -1;47659 -1;47711 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15277 B17472.131;27241 B17472.74;30268 B17472.75;34302 B17472.76;36632 B17472.77;34303 B17472.78;36633 B17472.79;42035 B17472.80;42828 B17472.81;39697 B17472.82;41868 B17472.141;42681 B17472.84;43316 B17472.85;45564 B17472.86;46143 B17472.87;46784 B17472.88;47104 B17472.89;39713 B17472.90;41870 B17472.142;45566 B17472.92;46144 B17472.93;42684 B17472.94;43318 B17472.95;46785 B17472.96;47105 B17472.97;46510 B17472.98;47322 B17472.99;47435 B17472.100;47554 B17472.101;47437 B17472.102;47555 B17472.103;47659 B17472.104;47711 B17472.105"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15271 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1423395) 67108864, degreeTerms% "15271 1;15276 -1;27244 -1;30268 -1;34310 -1;36632 -1;34311 -1;36633 -1;42037 -1;42828 -1;39715 -1;41868 -1;42689 -1;43316 -1;45569 -1;46143 -1;46788 -1;47104 -1;39720 -1;41870 -1;45570 -1;46144 -1;42691 -1;43318 -1;46789 -1;47105 -1;46526 -1;47322 -1;47439 -1;47554 -1;47441 -1;47555 -1;47661 -1;47711 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15276 B17472.131;27244 B17472.134;30268 B17472.75;34310 B17472.108;36632 B17472.77;34311 B17472.135;36633 B17472.79;42037 B17472.110;42828 B17472.81;39715 B17472.124;41868 B17472.141;42689 B17472.112;43316 B17472.85;45569 B17472.126;46143 B17472.87;46788 B17472.114;47104 B17472.89;39720 B17472.136;41870 B17472.142;45570 B17472.116;46144 B17472.93;42691 B17472.137;43318 B17472.95;46789 B17472.118;47105 B17472.97;46526 B17472.128;47322 B17472.99;47439 B17472.120;47554 B17472.101;47441 B17472.130;47555 B17472.103;47661 B17472.122;47711 B17472.105"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15271 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-133339) 8388608, degreeTerms% "15271 1;15275 -1;31131 -1;34302 -1;34310 -1;36632 -1;39887 -1;42035 -1;42037 -1;42828 -1;40242 -1;42681 -1;42689 -1;43316 -1;46300 -1;46784 -1;46788 -1;47104 -1;44283 -1;45566 -1;45570 -1;46144 -1;46301 -1;46785 -1;46789 -1;47105 -1;46933 -1;47435 -1;47439 -1;47554 -1;47609 -1;47659 -1;47661 -1;47711 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15275 B17472.131;31131 B17472.107;34302 B17472.76;34310 B17472.108;36632 B17472.77;39887 B17472.109;42035 B17472.80;42037 B17472.110;42828 B17472.81;40242 B17472.111;42681 B17472.84;42689 B17472.112;43316 B17472.85;46300 B17472.113;46784 B17472.88;46788 B17472.114;47104 B17472.89;44283 B17472.115;45566 B17472.92;45570 B17472.116;46144 B17472.93;46301 B17472.117;46785 B17472.96;46789 B17472.118;47105 B17472.97;46933 B17472.119;47435 B17472.100;47439 B17472.120;47554 B17472.101;47609 B17472.121;47659 B17472.104;47661 B17472.122;47711 B17472.105"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15271 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-665651) 33554432, degreeTerms% "15271 1;15274 -1;31132 -1;34303 -1;34311 -1;36633 -1;39887 -1;42035 -1;42037 -1;42828 -1;44270 -1;45564 -1;45569 -1;46143 -1;46300 -1;46784 -1;46788 -1;47104 -1;40258 -1;42684 -1;42691 -1;43318 -1;46301 -1;46785 -1;46789 -1;47105 -1;46950 -1;47437 -1;47441 -1;47555 -1;47609 -1;47659 -1;47661 -1;47711 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15274 B17472.131;31132 B17472.138;34303 B17472.78;34311 B17472.135;36633 B17472.79;39887 B17472.109;42035 B17472.80;42037 B17472.110;42828 B17472.81;44270 B17472.125;45564 B17472.86;45569 B17472.126;46143 B17472.87;46300 B17472.113;46784 B17472.88;46788 B17472.114;47104 B17472.89;40258 B17472.139;42684 B17472.94;42691 B17472.137;43318 B17472.95;46301 B17472.117;46785 B17472.96;46789 B17472.118;47105 B17472.97;46950 B17472.129;47437 B17472.102;47441 B17472.130;47555 B17472.103;47609 B17472.121;47659 B17472.104;47661 B17472.122;47711 B17472.105"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17488
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17504

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15271 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1248715) 67108864, degreeTerms% "15271 1;15273 -1;37928 -1;39697 -1;39715 -1;41868 -1;40242 -1;42681 -1;42689 -1;43316 -1;44270 -1;45564 -1;45569 -1;46143 -1;46300 -1;46784 -1;46788 -1;47104 -1;44606 -1;46510 -1;46526 -1;47322 -1;46933 -1;47435 -1;47439 -1;47554 -1;46950 -1;47437 -1;47441 -1;47555 -1;47609 -1;47659 -1;47661 -1;47711 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15273 B17472.131;37928 B17472.123;39697 B17472.82;39715 B17472.124;41868 B17472.141;40242 B17472.111;42681 B17472.84;42689 B17472.112;43316 B17472.85;44270 B17472.125;45564 B17472.86;45569 B17472.126;46143 B17472.87;46300 B17472.113;46784 B17472.88;46788 B17472.114;47104 B17472.89;44606 B17472.127;46510 B17472.98;46526 B17472.128;47322 B17472.99;46933 B17472.119;47435 B17472.100;47439 B17472.120;47554 B17472.101;46950 B17472.129;47437 B17472.102;47441 B17472.130;47555 B17472.103;47609 B17472.121;47659 B17472.104;47661 B17472.122;47711 B17472.105"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15271 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-345625) 33554432, degreeTerms% "15271 1;15272 -1;37955 -1;39713 -1;39720 -1;41870 -1;44283 -1;45566 -1;45570 -1;46144 -1;40258 -1;42684 -1;42691 -1;43318 -1;46301 -1;46785 -1;46789 -1;47105 -1;44606 -1;46510 -1;46526 -1;47322 -1;46933 -1;47435 -1;47439 -1;47554 -1;46950 -1;47437 -1;47441 -1;47555 -1;47609 -1;47659 -1;47661 -1;47711 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15272 B17472.131;37955 B17472.140;39713 B17472.90;39720 B17472.136;41870 B17472.142;44283 B17472.115;45566 B17472.92;45570 B17472.116;46144 B17472.93;40258 B17472.139;42684 B17472.94;42691 B17472.137;43318 B17472.95;46301 B17472.117;46785 B17472.96;46789 B17472.118;47105 B17472.97;44606 B17472.127;46510 B17472.98;46526 B17472.128;47322 B17472.99;46933 B17472.119;47435 B17472.100;47439 B17472.120;47554 B17472.101;46950 B17472.129;47437 B17472.102;47441 B17472.130;47555 B17472.103;47609 B17472.121;47659 B17472.104;47661 B17472.122;47711 B17472.105"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15278 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-524883) 67108864, degreeTerms% "15278 1;15281 -1;27245 -1;30270 -1;34306 -2;36634 -2;42038 -1;42829 -1;39721 -2;41871 -2;42686 -2;43319 -2;45571 -2;46145 -2;46790 -2;47106 -2;46530 -1;47323 -1;47443 -2;47557 -2;47664 -1;47714 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15281 B17472.73;27245 B17472.74;30270 B17472.75;34306 B17472.76;36634 B17472.77;34306 B17472.78;36634 B17472.79;42038 B17472.80;42829 B17472.81;39721 B17472.82;41871 B17472.83;42686 B17472.84;43319 B17472.85;45571 B17472.86;46145 B17472.87;46790 B17472.88;47106 B17472.89;39721 B17472.90;41871 B17472.91;45571 B17472.92;46145 B17472.93;42686 B17472.94;43319 B17472.95;46790 B17472.96;47106 B17472.97;46530 B17472.98;47323 B17472.143;47443 B17472.100;47557 B17472.101;47443 B17472.102;47557 B17472.103;47664 B17472.104;47714 B17472.105"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-524883) 67108864, degreeTerms% "15278 1;15281 -1;27245 -1;30270 -1;34306 -2;36634 -2;42038 -1;42829 -1;39721 -2;41871 -2;42686 -2;43319 -2;45571 -2;46145 -2;46790 -2;47106 -2;46530 -1;47323 -1;47443 -2;47557 -2;47664 -1;47714 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15278 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-120051) 16777216, degreeTerms% "15278 1;15280 -1;31111 -1;34306 -2;36634 -1;39859 -1;42038 -2;42829 -1;40220 -1;42686 -2;43319 -1;46274 -2;46790 -4;47106 -2;44256 -1;45571 -2;46145 -1;46916 -1;47443 -2;47557 -1;47612 -1;47664 -2;47714 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15280 B17472.106;31111 B17472.107;34306 B17472.76;34306 B17472.108;36634 B17472.77;39859 B17472.109;42038 B17472.80;42038 B17472.110;42829 B17472.81;40220 B17472.111;42686 B17472.84;42686 B17472.112;43319 B17472.85;46274 B17472.113;46790 B17472.88;46790 B17472.114;47106 B17472.89;44256 B17472.115;45571 B17472.92;45571 B17472.116;46145 B17472.93;46274 B17472.117;46790 B17472.96;46790 B17472.118;47106 B17472.97;46916 B17472.119;47443 B17472.100;47443 B17472.120;47557 B17472.101;47612 B17472.121;47664 B17472.104;47664 B17472.122;47714 B17472.105"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15278 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-120051) 16777216, degreeTerms% "15278 1;15280 -1;31111 -1;34306 -2;36634 -1;39859 -1;42038 -2;42829 -1;44256 -1;45571 -2;46145 -1;46274 -2;46790 -4;47106 -2;40220 -1;42686 -2;43319 -1;46916 -1;47443 -2;47557 -1;47612 -1;47664 -2;47714 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15280 B17472.106;31111 B17472.107;34306 B17472.76;34306 B17472.108;36634 B17472.77;39859 B17472.109;42038 B17472.80;42038 B17472.110;42829 B17472.81;40220 B17472.111;42686 B17472.84;42686 B17472.112;43319 B17472.85;46274 B17472.113;46790 B17472.88;46790 B17472.114;47106 B17472.89;44256 B17472.115;45571 B17472.92;45571 B17472.116;46145 B17472.93;46274 B17472.117;46790 B17472.96;46790 B17472.118;47106 B17472.97;46916 B17472.119;47443 B17472.100;47443 B17472.120;47557 B17472.101;47612 B17472.121;47664 B17472.104;47664 B17472.122;47714 B17472.105"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15278 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-949009) 67108864, degreeTerms% "15278 1;15279 -1;37956 -1;39721 -2;41871 -1;40220 -1;42686 -2;43319 -1;44256 -1;45571 -2;46145 -1;46274 -1;46790 -2;47106 -1;44628 -1;46530 -2;47323 -1;46916 -2;47443 -4;47557 -2;47612 -1;47664 -2;47714 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15279 B17472.106;37956 B17472.123;39721 B17472.82;39721 B17472.124;41871 B17472.83;40220 B17472.111;42686 B17472.84;42686 B17472.112;43319 B17472.85;44256 B17472.125;45571 B17472.86;45571 B17472.126;46145 B17472.87;46274 B17472.113;46790 B17472.88;46790 B17472.114;47106 B17472.89;44628 B17472.127;46530 B17472.98;46530 B17472.128;47323 B17472.143;46916 B17472.119;47443 B17472.100;47443 B17472.120;47557 B17472.101;46916 B17472.129;47443 B17472.102;47443 B17472.130;47557 B17472.103;47612 B17472.121;47664 B17472.104;47664 B17472.122;47714 B17472.105"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15278 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-949009) 67108864, degreeTerms% "15278 1;15279 -1;37956 -1;39721 -2;41871 -1;44256 -1;45571 -2;46145 -1;40220 -1;42686 -2;43319 -1;46274 -1;46790 -2;47106 -1;44628 -1;46530 -2;47323 -1;46916 -2;47443 -4;47557 -2;47612 -1;47664 -2;47714 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15279 B17472.106;37956 B17472.123;39721 B17472.82;39721 B17472.124;41871 B17472.83;40220 B17472.111;42686 B17472.84;42686 B17472.112;43319 B17472.85;44256 B17472.125;45571 B17472.86;45571 B17472.126;46145 B17472.87;46274 B17472.113;46790 B17472.88;46790 B17472.114;47106 B17472.89;44628 B17472.127;46530 B17472.98;46530 B17472.128;47323 B17472.143;46916 B17472.119;47443 B17472.100;47443 B17472.120;47557 B17472.101;46916 B17472.129;47443 B17472.102;47443 B17472.130;47557 B17472.103;47612 B17472.121;47664 B17472.104;47664 B17472.122;47714 B17472.105"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15282 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1305509) 67108864, degreeTerms% "15282 1;15287 -1;27246 -1;30271 -1;34307 -1;36635 -1;34312 -1;36636 -1;42040 -1;42831 -1;39722 -1;41872 -1;42688 -1;43320 -1;45572 -1;46146 -1;46792 -1;47107 -1;39716 -1;41871 -1;45573 -1;46147 -1;42692 -1;43321 -1;46794 -1;47109 -1;46527 -1;47323 -1;47444 -1;47558 -1;47447 -1;47559 -1;47665 -1;47715 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15287 B17472.144;27246 B17472.74;30271 B17472.75;34307 B17472.76;36635 B17472.77;34312 B17472.78;36636 B17472.79;42040 B17472.80;42831 B17472.81;39722 B17472.82;41872 B17472.83;42688 B17472.84;43320 B17472.85;45572 B17472.86;46146 B17472.87;46792 B17472.88;47107 B17472.89;39716 B17472.90;41871 B17472.142;45573 B17472.92;46147 B17472.93;42692 B17472.94;43321 B17472.95;46794 B17472.96;47109 B17472.97;46527 B17472.145;47323 B17472.146;47444 B17472.100;47558 B17472.101;47447 B17472.102;47559 B17472.103;47665 B17472.104;47715 B17472.105"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1305509) 67108864, degreeTerms% "15282 1;15287 -1;27246 -1;30271 -1;34307 -1;36635 -1;34312 -1;36636 -1;42040 -1;42831 -1;39722 -1;41872 -1;42688 -1;43320 -1;45572 -1;46146 -1;46792 -1;47107 -1;39716 -1;41871 -1;45573 -1;46147 -1;42692 -1;43321 -1;46794 -1;47109 -1;46527 -1;47323 -1;47444 -1;47558 -1;47447 -1;47559 -1;47665 -1;47715 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15282 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-614931) 33554432, degreeTerms% "15282 1;15286 -1;31118 -1;34307 -2;36635 -1;39878 -1;42040 -2;42831 -1;40228 -1;42688 -2;43320 -1;46291 -1;46792 -2;47107 -1;44235 -1;45573 -2;46147 -1;46302 -1;46794 -2;47109 -1;46893 -1;47444 -2;47558 -1;47613 -1;47665 -2;47715 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15286 B17472.131;31118 B17472.107;34307 B17472.76;34307 B17472.108;36635 B17472.77;39878 B17472.109;42040 B17472.80;42040 B17472.110;42831 B17472.81;40228 B17472.111;42688 B17472.84;42688 B17472.112;43320 B17472.85;46291 B17472.113;46792 B17472.88;46792 B17472.114;47107 B17472.89;44235 B17472.115;45573 B17472.92;45573 B17472.116;46147 B17472.93;46302 B17472.117;46794 B17472.96;46794 B17472.118;47109 B17472.97;46893 B17472.119;47444 B17472.100;47444 B17472.120;47558 B17472.101;47613 B17472.121;47665 B17472.104;47665 B17472.122;47715 B17472.105"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15282 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2153337) 67108864, degreeTerms% "15282 1;15285 -1;31133 -1;34312 -2;36636 -1;39878 -1;42040 -2;42831 -1;44284 -1;45572 -2;46146 -1;46291 -1;46792 -2;47107 -1;40249 -1;42692 -2;43321 -1;46302 -1;46794 -2;47109 -1;46940 -1;47447 -2;47559 -1;47613 -1;47665 -2;47715 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15285 B17472.131;31133 B17472.138;34312 B17472.78;34312 B17472.135;36636 B17472.79;39878 B17472.109;42040 B17472.80;42040 B17472.110;42831 B17472.81;44284 B17472.125;45572 B17472.86;45572 B17472.126;46146 B17472.87;46291 B17472.113;46792 B17472.88;46792 B17472.114;47107 B17472.89;40249 B17472.139;42692 B17472.94;42692 B17472.137;43321 B17472.95;46302 B17472.117;46794 B17472.96;46794 B17472.118;47109 B17472.97;46940 B17472.129;47447 B17472.102;47447 B17472.130;47559 B17472.103;47613 B17472.121;47665 B17472.104;47665 B17472.122;47715 B17472.105"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15282 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-124827) 8388608, degreeTerms% "15282 1;15284 -1;37957 -1;39722 -2;41872 -1;40228 -1;42688 -2;43320 -1;44284 -1;45572 -2;46146 -1;46291 -1;46792 -2;47107 -1;44616 -1;46527 -2;47323 -1;46893 -1;47444 -2;47558 -1;46940 -1;47447 -2;47559 -1;47613 -1;47665 -2;47715 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15284 B17472.131;37957 B17472.123;39722 B17472.82;39722 B17472.124;41872 B17472.83;40228 B17472.111;42688 B17472.84;42688 B17472.112;43320 B17472.85;44284 B17472.125;45572 B17472.86;45572 B17472.126;46146 B17472.87;46291 B17472.113;46792 B17472.88;46792 B17472.114;47107 B17472.89;44616 B17472.147;46527 B17472.145;46527 B17472.148;47323 B17472.146;46893 B17472.119;47444 B17472.100;47444 B17472.120;47558 B17472.101;46940 B17472.129;47447 B17472.102;47447 B17472.130;47559 B17472.103;47613 B17472.121;47665 B17472.104;47665 B17472.122;47715 B17472.105"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15282 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-921237) 33554432, degreeTerms% "15282 1;15283 -1;37939 -1;39716 -2;41871 -1;44235 -1;45573 -2;46147 -1;40249 -1;42692 -2;43321 -1;46302 -1;46794 -2;47109 -1;44616 -1;46527 -2;47323 -1;46893 -1;47444 -2;47558 -1;46940 -1;47447 -2;47559 -1;47613 -1;47665 -2;47715 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15283 B17472.131;37939 B17472.140;39716 B17472.90;39716 B17472.136;41871 B17472.142;44235 B17472.115;45573 B17472.92;45573 B17472.116;46147 B17472.93;40249 B17472.139;42692 B17472.94;42692 B17472.137;43321 B17472.95;46302 B17472.117;46794 B17472.96;46794 B17472.118;47109 B17472.97;44616 B17472.147;46527 B17472.145;46527 B17472.148;47323 B17472.146;46893 B17472.119;47444 B17472.100;47444 B17472.120;47558 B17472.101;46940 B17472.129;47447 B17472.102;47447 B17472.130;47559 B17472.103;47613 B17472.121;47665 B17472.104;47665 B17472.122;47715 B17472.105"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15288 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-472045) 16777216, degreeTerms% "15288 1;15294 -1;27247 -1;30272 -1;34286 -1;36637 -1;34313 -1;36648 -1;42032 -1;42832 -1;39723 -1;41873 -1;42665 -1;43322 -1;45576 -1;46149 -1;46780 -1;47110 -1;39735 -1;41887 -1;45561 -1;46161 -1;42707 -1;43342 -1;46796 -1;47122 -1;46531 -1;47324 -1;47432 -1;47560 -1;47462 -1;47576 -1;47666 -1;47716 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15294 B17472.131;27247 B17472.74;30272 B17472.75;34286 B17472.76;36637 B17472.77;34313 B17472.78;36648 B17472.79;42032 B17472.149;42832 B17472.81;39723 B17472.82;41873 B17472.83;42665 B17472.84;43322 B17472.85;45576 B17472.86;46149 B17472.87;46780 B17472.150;47110 B17472.89;39735 B17472.90;41887 B17472.91;45561 B17472.151;46161 B17472.93;42707 B17472.94;43342 B17472.95;46796 B17472.96;47122 B17472.97;46531 B17472.98;47324 B17472.132;47432 B17472.152;47560 B17472.101;47462 B17472.102;47576 B17472.133;47666 B17472.104;47716 B17472.105"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15288 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1964757) 67108864, degreeTerms% "15288 1;15293 -1;27274 -1;30272 -1;34355 -1;36637 -1;34381 -1;36648 -1;42048 -1;42832 -1;39786 -1;41873 -1;42740 -1;43322 -1;45600 -1;46149 -1;46825 -1;47110 -1;39791 -1;41887 -1;45609 -1;46161 -1;42775 -1;43342 -1;46831 -1;47122 -1;46570 -1;47324 -1;47474 -1;47560 -1;47489 -1;47576 -1;47686 -1;47716 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15293 B17472.131;27274 B17472.134;30272 B17472.75;34355 B17472.108;36637 B17472.77;34381 B17472.135;36648 B17472.79;42048 B17472.110;42832 B17472.81;39786 B17472.124;41873 B17472.83;42740 B17472.112;43322 B17472.85;45600 B17472.126;46149 B17472.87;46825 B17472.114;47110 B17472.89;39791 B17472.136;41887 B17472.91;45609 B17472.116;46161 B17472.93;42775 B17472.137;43342 B17472.95;46831 B17472.118;47122 B17472.97;46570 B17472.128;47324 B17472.132;47474 B17472.120;47560 B17472.101;47489 B17472.130;47576 B17472.133;47686 B17472.122;47716 B17472.105"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17504
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17520

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15288 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1726781) 67108864, degreeTerms% "15288 1;15292 -1;31095 -1;34286 -1;34355 -1;36637 -1;39861 -1;42032 -1;42048 -1;42832 -1;40200 -1;42665 -1;42740 -1;43322 -1;46256 -1;46780 -1;46825 -1;47110 -1;44239 -1;45561 -1;45609 -1;46161 -1;46305 -1;46796 -1;46831 -1;47122 -1;46895 -1;47432 -1;47474 -1;47560 -1;47614 -1;47666 -1;47686 -1;47716 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15292 B17472.131;31095 B17472.107;34286 B17472.76;34355 B17472.108;36637 B17472.77;39861 B17472.109;42032 B17472.149;42048 B17472.110;42832 B17472.81;40200 B17472.111;42665 B17472.84;42740 B17472.112;43322 B17472.85;46256 B17472.113;46780 B17472.150;46825 B17472.114;47110 B17472.89;44239 B17472.115;45561 B17472.151;45609 B17472.116;46161 B17472.93;46305 B17472.117;46796 B17472.96;46831 B17472.118;47122 B17472.97;46895 B17472.119;47432 B17472.152;47474 B17472.120;47560 B17472.101;47614 B17472.121;47666 B17472.104;47686 B17472.122;47716 B17472.105"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15288 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-733551) 33554432, degreeTerms% "15288 1;15291 -1;31134 -1;34313 -1;34381 -1;36648 -1;39861 -1;42032 -1;42048 -1;42832 -1;44285 -1;45576 -1;45600 -1;46149 -1;46256 -1;46780 -1;46825 -1;47110 -1;40259 -1;42707 -1;42775 -1;43342 -1;46305 -1;46796 -1;46831 -1;47122 -1;46958 -1;47462 -1;47489 -1;47576 -1;47614 -1;47666 -1;47686 -1;47716 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15291 B17472.131;31134 B17472.138;34313 B17472.78;34381 B17472.135;36648 B17472.79;39861 B17472.109;42032 B17472.149;42048 B17472.110;42832 B17472.81;44285 B17472.125;45576 B17472.86;45600 B17472.126;46149 B17472.87;46256 B17472.113;46780 B17472.150;46825 B17472.114;47110 B17472.89;40259 B17472.139;42707 B17472.94;42775 B17472.137;43342 B17472.95;46305 B17472.117;46796 B17472.96;46831 B17472.118;47122 B17472.97;46958 B17472.129;47462 B17472.102;47489 B17472.130;47576 B17472.133;47614 B17472.121;47666 B17472.104;47686 B17472.122;47716 B17472.105"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15288 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1264473) 67108864, degreeTerms% "15288 1;15290 -1;37958 -1;39723 -1;39786 -1;41873 -1;40200 -1;42665 -1;42740 -1;43322 -1;44285 -1;45576 -1;45600 -1;46149 -1;46256 -1;46780 -1;46825 -1;47110 -1;44629 -1;46531 -1;46570 -1;47324 -1;46895 -1;47432 -1;47474 -1;47560 -1;46958 -1;47462 -1;47489 -1;47576 -1;47614 -1;47666 -1;47686 -1;47716 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15290 B17472.131;37958 B17472.123;39723 B17472.82;39786 B17472.124;41873 B17472.83;40200 B17472.111;42665 B17472.84;42740 B17472.112;43322 B17472.85;44285 B17472.125;45576 B17472.86;45600 B17472.126;46149 B17472.87;46256 B17472.113;46780 B17472.150;46825 B17472.114;47110 B17472.89;44629 B17472.127;46531 B17472.98;46570 B17472.128;47324 B17472.132;46895 B17472.119;47432 B17472.152;47474 B17472.120;47560 B17472.101;46958 B17472.129;47462 B17472.102;47489 B17472.130;47576 B17472.133;47614 B17472.121;47666 B17472.104;47686 B17472.122;47716 B17472.105"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15288 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1213863) 67108864, degreeTerms% "15288 1;15289 -1;37966 -1;39735 -1;39791 -1;41887 -1;44239 -1;45561 -1;45609 -1;46161 -1;40259 -1;42707 -1;42775 -1;43342 -1;46305 -1;46796 -1;46831 -1;47122 -1;44629 -1;46531 -1;46570 -1;47324 -1;46895 -1;47432 -1;47474 -1;47560 -1;46958 -1;47462 -1;47489 -1;47576 -1;47614 -1;47666 -1;47686 -1;47716 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15289 B17472.131;37966 B17472.140;39735 B17472.90;39791 B17472.136;41887 B17472.91;44239 B17472.115;45561 B17472.151;45609 B17472.116;46161 B17472.93;40259 B17472.139;42707 B17472.94;42775 B17472.137;43342 B17472.95;46305 B17472.117;46796 B17472.96;46831 B17472.118;47122 B17472.97;44629 B17472.127;46531 B17472.98;46570 B17472.128;47324 B17472.132;46895 B17472.119;47432 B17472.152;47474 B17472.120;47560 B17472.101;46958 B17472.129;47462 B17472.102;47489 B17472.130;47576 B17472.133;47614 B17472.121;47666 B17472.104;47686 B17472.122;47716 B17472.105"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15295 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-892577) 67108864, degreeTerms% "15295 1;15299 -1;27248 -1;30273 -1;34288 -2;36638 -2;42033 -1;42833 -1;39724 -2;41875 -2;42668 -2;43324 -2;45564 -2;46150 -2;46782 -2;47111 -2;46532 -1;47326 -1;47437 -2;47563 -2;47667 -1;47717 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15299 B17472.106;27248 B17472.74;30273 B17472.75;34288 B17472.76;36638 B17472.77;34288 B17472.78;36638 B17472.79;42033 B17472.153;42833 B17472.81;39724 B17472.82;41875 B17472.83;42668 B17472.84;43324 B17472.85;45564 B17472.154;46150 B17472.87;46782 B17472.150;47111 B17472.89;39724 B17472.90;41875 B17472.91;45564 B17472.151;46150 B17472.93;42668 B17472.94;43324 B17472.95;46782 B17472.155;47111 B17472.97;46532 B17472.98;47326 B17472.143;47437 B17472.152;47563 B17472.101;47437 B17472.156;47563 B17472.103;47667 B17472.104;47717 B17472.105"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15295 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1032809) 67108864, degreeTerms% "15295 1;15298 -1;27275 -1;30273 -1;34359 -2;36638 -2;42049 -1;42833 -1;39787 -2;41875 -2;42745 -2;43324 -2;45601 -2;46150 -2;46826 -2;47111 -2;46571 -1;47326 -1;47476 -2;47563 -2;47687 -1;47717 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15298 B17472.106;27275 B17472.134;30273 B17472.75;34359 B17472.108;36638 B17472.77;34359 B17472.135;36638 B17472.79;42049 B17472.110;42833 B17472.81;39787 B17472.124;41875 B17472.83;42745 B17472.112;43324 B17472.85;45601 B17472.126;46150 B17472.87;46826 B17472.114;47111 B17472.89;39787 B17472.136;41875 B17472.91;45601 B17472.116;46150 B17472.93;42745 B17472.137;43324 B17472.95;46826 B17472.118;47111 B17472.97;46571 B17472.128;47326 B17472.143;47476 B17472.120;47563 B17472.101;47476 B17472.130;47563 B17472.103;47687 B17472.122;47717 B17472.105"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15295 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-868837) 33554432, degreeTerms% "15295 1;15297 -1;31101 -1;34288 -1;34359 -1;36638 -1;39865 -1;42033 -1;42049 -1;42833 -1;40210 -1;42668 -1;42745 -1;43324 -1;46262 -2;46782 -2;46826 -2;47111 -2;44247 -1;45564 -1;45601 -1;46150 -1;46907 -1;47437 -1;47476 -1;47563 -1;47615 -1;47667 -1;47687 -1;47717 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15297 B17472.106;31101 B17472.107;34288 B17472.76;34359 B17472.108;36638 B17472.77;39865 B17472.109;42033 B17472.153;42049 B17472.110;42833 B17472.81;40210 B17472.111;42668 B17472.84;42745 B17472.112;43324 B17472.85;46262 B17472.113;46782 B17472.150;46826 B17472.114;47111 B17472.89;44247 B17472.115;45564 B17472.151;45601 B17472.116;46150 B17472.93;46262 B17472.117;46782 B17472.155;46826 B17472.118;47111 B17472.97;46907 B17472.119;47437 B17472.152;47476 B17472.120;47563 B17472.101;47615 B17472.121;47667 B17472.104;47687 B17472.122;47717 B17472.105"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15295 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-868837) 33554432, degreeTerms% "15295 1;15297 -1;31101 -1;34288 -1;34359 -1;36638 -1;39865 -1;42033 -1;42049 -1;42833 -1;44247 -1;45564 -1;45601 -1;46150 -1;46262 -2;46782 -2;46826 -2;47111 -2;40210 -1;42668 -1;42745 -1;43324 -1;46907 -1;47437 -1;47476 -1;47563 -1;47615 -1;47667 -1;47687 -1;47717 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15297 B17472.106;31101 B17472.107;34288 B17472.76;34359 B17472.108;36638 B17472.77;39865 B17472.109;42033 B17472.153;42049 B17472.110;42833 B17472.81;40210 B17472.111;42668 B17472.84;42745 B17472.112;43324 B17472.85;46262 B17472.113;46782 B17472.150;46826 B17472.114;47111 B17472.89;44247 B17472.115;45564 B17472.151;45601 B17472.116;46150 B17472.93;46262 B17472.117;46782 B17472.155;46826 B17472.118;47111 B17472.97;46907 B17472.119;47437 B17472.152;47476 B17472.120;47563 B17472.101;47615 B17472.121;47667 B17472.104;47687 B17472.122;47717 B17472.105"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15295 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1011147) 67108864, degreeTerms% "15295 1;15296 -1;37959 -1;39724 -1;39787 -1;41875 -1;40210 -1;42668 -1;42745 -1;43324 -1;44247 -1;45564 -1;45601 -1;46150 -1;46262 -1;46782 -1;46826 -1;47111 -1;44630 -1;46532 -1;46571 -1;47326 -1;46907 -2;47437 -2;47476 -2;47563 -2;47615 -1;47667 -1;47687 -1;47717 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15296 B17472.106;37959 B17472.123;39724 B17472.82;39787 B17472.124;41875 B17472.83;40210 B17472.111;42668 B17472.84;42745 B17472.112;43324 B17472.85;44247 B17472.125;45564 B17472.154;45601 B17472.126;46150 B17472.87;46262 B17472.113;46782 B17472.150;46826 B17472.114;47111 B17472.89;44630 B17472.127;46532 B17472.98;46571 B17472.128;47326 B17472.143;46907 B17472.119;47437 B17472.152;47476 B17472.120;47563 B17472.101;46907 B17472.129;47437 B17472.156;47476 B17472.130;47563 B17472.103;47615 B17472.121;47667 B17472.104;47687 B17472.122;47717 B17472.105"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15295 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1011147) 67108864, degreeTerms% "15295 1;15296 -1;37959 -1;39724 -1;39787 -1;41875 -1;44247 -1;45564 -1;45601 -1;46150 -1;40210 -1;42668 -1;42745 -1;43324 -1;46262 -1;46782 -1;46826 -1;47111 -1;44630 -1;46532 -1;46571 -1;47326 -1;46907 -2;47437 -2;47476 -2;47563 -2;47615 -1;47667 -1;47687 -1;47717 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15296 B17472.106;37959 B17472.123;39724 B17472.82;39787 B17472.124;41875 B17472.83;40210 B17472.111;42668 B17472.84;42745 B17472.112;43324 B17472.85;44247 B17472.125;45564 B17472.154;45601 B17472.126;46150 B17472.87;46262 B17472.113;46782 B17472.150;46826 B17472.114;47111 B17472.89;44630 B17472.127;46532 B17472.98;46571 B17472.128;47326 B17472.143;46907 B17472.119;47437 B17472.152;47476 B17472.120;47563 B17472.101;46907 B17472.129;47437 B17472.156;47476 B17472.130;47563 B17472.103;47615 B17472.121;47667 B17472.104;47687 B17472.122;47717 B17472.105"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15300 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-793859) 33554432, degreeTerms% "15300 1;15306 -1;27249 -1;30274 -1;34289 -1;36639 -1;34315 -1;36650 -1;42034 -1;42835 -1;39698 -1;41874 -1;42667 -1;43323 -1;45577 -1;46151 -1;46783 -1;47112 -1;39736 -1;41888 -1;45565 -1;46163 -1;42709 -1;43344 -1;46798 -1;47125 -1;46511 -1;47325 -1;47434 -1;47562 -1;47463 -1;47578 -1;47668 -1;47718 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15306 B17472.131;27249 B17472.74;30274 B17472.75;34289 B17472.76;36639 B17472.77;34315 B17472.78;36650 B17472.79;42034 B17472.149;42835 B17472.81;39698 B17472.82;41874 B17472.83;42667 B17472.84;43323 B17472.85;45577 B17472.86;46151 B17472.87;46783 B17472.150;47112 B17472.89;39736 B17472.90;41888 B17472.142;45565 B17472.151;46163 B17472.93;42709 B17472.94;43344 B17472.95;46798 B17472.96;47125 B17472.97;46511 B17472.98;47325 B17472.157;47434 B17472.152;47562 B17472.101;47463 B17472.102;47578 B17472.133;47668 B17472.104;47718 B17472.105"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15300 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-302911) 16777216, degreeTerms% "15300 1;15305 -1;27276 -1;30274 -1;34360 -1;36639 -1;34383 -1;36650 -1;42050 -1;42835 -1;39768 -1;41874 -1;42744 -1;43323 -1;45602 -1;46151 -1;46827 -1;47112 -1;39792 -1;41888 -1;45611 -1;46163 -1;42776 -1;43344 -1;46833 -1;47125 -1;46555 -1;47325 -1;47475 -1;47562 -1;47490 -1;47578 -1;47688 -1;47718 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15305 B17472.131;27276 B17472.134;30274 B17472.75;34360 B17472.108;36639 B17472.77;34383 B17472.135;36650 B17472.79;42050 B17472.110;42835 B17472.81;39768 B17472.124;41874 B17472.83;42744 B17472.112;43323 B17472.85;45602 B17472.126;46151 B17472.87;46827 B17472.114;47112 B17472.89;39792 B17472.136;41888 B17472.142;45611 B17472.116;46163 B17472.93;42776 B17472.137;43344 B17472.95;46833 B17472.118;47125 B17472.97;46555 B17472.128;47325 B17472.157;47475 B17472.120;47562 B17472.101;47490 B17472.130;47578 B17472.133;47688 B17472.122;47718 B17472.105"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15300 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1333059) 67108864, degreeTerms% "15300 1;15304 -1;31102 -1;34289 -1;34360 -1;36639 -1;39870 -1;42034 -1;42050 -1;42835 -1;40205 -1;42667 -1;42744 -1;43323 -1;46263 -1;46783 -1;46827 -1;47112 -1;44248 -1;45565 -1;45611 -1;46163 -1;46307 -1;46798 -1;46833 -1;47125 -1;46899 -1;47434 -1;47475 -1;47562 -1;47616 -1;47668 -1;47688 -1;47718 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15304 B17472.131;31102 B17472.107;34289 B17472.76;34360 B17472.108;36639 B17472.77;39870 B17472.109;42034 B17472.149;42050 B17472.110;42835 B17472.81;40205 B17472.111;42667 B17472.84;42744 B17472.112;43323 B17472.85;46263 B17472.113;46783 B17472.150;46827 B17472.114;47112 B17472.89;44248 B17472.115;45565 B17472.151;45611 B17472.116;46163 B17472.93;46307 B17472.117;46798 B17472.96;46833 B17472.118;47125 B17472.97;46899 B17472.119;47434 B17472.152;47475 B17472.120;47562 B17472.101;47616 B17472.121;47668 B17472.104;47688 B17472.122;47718 B17472.105"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15300 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-786777) 33554432, degreeTerms% "15300 1;15303 -1;31136 -1;34315 -1;34383 -1;36650 -1;39870 -1;42034 -1;42050 -1;42835 -1;44271 -1;45577 -1;45602 -1;46151 -1;46263 -1;46783 -1;46827 -1;47112 -1;40260 -1;42709 -1;42776 -1;43344 -1;46307 -1;46798 -1;46833 -1;47125 -1;46951 -1;47463 -1;47490 -1;47578 -1;47616 -1;47668 -1;47688 -1;47718 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15303 B17472.131;31136 B17472.138;34315 B17472.78;34383 B17472.135;36650 B17472.79;39870 B17472.109;42034 B17472.149;42050 B17472.110;42835 B17472.81;44271 B17472.125;45577 B17472.86;45602 B17472.126;46151 B17472.87;46263 B17472.113;46783 B17472.150;46827 B17472.114;47112 B17472.89;40260 B17472.139;42709 B17472.94;42776 B17472.137;43344 B17472.95;46307 B17472.117;46798 B17472.96;46833 B17472.118;47125 B17472.97;46951 B17472.129;47463 B17472.102;47490 B17472.130;47578 B17472.133;47616 B17472.121;47668 B17472.104;47688 B17472.122;47718 B17472.105"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15300 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1424243) 67108864, degreeTerms% "15300 1;15302 -1;37929 -1;39698 -1;39768 -1;41874 -1;40205 -1;42667 -1;42744 -1;43323 -1;44271 -1;45577 -1;45602 -1;46151 -1;46263 -1;46783 -1;46827 -1;47112 -1;44607 -1;46511 -1;46555 -1;47325 -1;46899 -1;47434 -1;47475 -1;47562 -1;46951 -1;47463 -1;47490 -1;47578 -1;47616 -1;47668 -1;47688 -1;47718 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15302 B17472.131;37929 B17472.123;39698 B17472.82;39768 B17472.124;41874 B17472.83;40205 B17472.111;42667 B17472.84;42744 B17472.112;43323 B17472.85;44271 B17472.125;45577 B17472.86;45602 B17472.126;46151 B17472.87;46263 B17472.113;46783 B17472.150;46827 B17472.114;47112 B17472.89;44607 B17472.127;46511 B17472.98;46555 B17472.128;47325 B17472.157;46899 B17472.119;47434 B17472.152;47475 B17472.120;47562 B17472.101;46951 B17472.129;47463 B17472.102;47490 B17472.130;47578 B17472.133;47616 B17472.121;47668 B17472.104;47688 B17472.122;47718 B17472.105"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15300 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1290691) 67108864, degreeTerms% "15300 1;15301 -1;37967 -1;39736 -1;39792 -1;41888 -1;44248 -1;45565 -1;45611 -1;46163 -1;40260 -1;42709 -1;42776 -1;43344 -1;46307 -1;46798 -1;46833 -1;47125 -1;44607 -1;46511 -1;46555 -1;47325 -1;46899 -1;47434 -1;47475 -1;47562 -1;46951 -1;47463 -1;47490 -1;47578 -1;47616 -1;47668 -1;47688 -1;47718 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15301 B17472.131;37967 B17472.140;39736 B17472.90;39792 B17472.136;41888 B17472.142;44248 B17472.115;45565 B17472.151;45611 B17472.116;46163 B17472.93;40260 B17472.139;42709 B17472.94;42776 B17472.137;43344 B17472.95;46307 B17472.117;46798 B17472.96;46833 B17472.118;47125 B17472.97;44607 B17472.127;46511 B17472.98;46555 B17472.128;47325 B17472.157;46899 B17472.119;47434 B17472.152;47475 B17472.120;47562 B17472.101;46951 B17472.129;47463 B17472.102;47490 B17472.130;47578 B17472.133;47616 B17472.121;47668 B17472.104;47688 B17472.122;47718 B17472.105"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17520
end
