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
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14784
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P023
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P043
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import ENReplay.Keys.P073

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows14784

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12506 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-858571) 33554432, degreeTerms% "12506 1;12509 -1;24300 -1;25299 -1;31691 -2;32517 -2;32552 -1;34854 -1;38437 -2;38713 -2;32568 -1;34857 -1;38444 -2;38720 -2;43792 -1;43810 -1;44082 -2;44146 -2;44848 -1;44883 -1;45007 -1;45061 -1;45009 -1;45063 -1;45082 -1;45106 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12509 B14784.0;24300 B14784.1;25299 B14784.2;31691 B14784.3;32517 B14784.4;32552 B14784.5;34854 B14784.6;38437 B14784.7;38713 B14784.8;32568 B14784.9;34857 B14784.10;38444 B14784.11;38720 B14784.12;43792 B14784.13;43810 B14784.14;44082 B14784.15;44146 B14784.16;31691 B14784.17;32517 B14784.18;44848 B14784.19;44883 B14784.20;38437 B14784.21;38713 B14784.22;45007 B14784.23;45061 B14784.24;38444 B14784.25;38720 B14784.26;45009 B14784.27;45063 B14784.28;44082 B14784.29;44146 B14784.30;45082 B14784.31;45106 B14784.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-858571) 33554432, degreeTerms% "12506 1;12509 -1;24300 -1;25299 -1;31691 -2;32517 -2;32552 -1;34854 -1;38437 -2;38713 -2;32568 -1;34857 -1;38444 -2;38720 -2;43792 -1;43810 -1;44082 -2;44146 -2;44848 -1;44883 -1;45007 -1;45061 -1;45009 -1;45063 -1;45082 -1;45106 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12506 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2114065) 67108864, degreeTerms% "12506 1;12508 -1;24324 -1;25309 -1;31697 -2;32523 -2;32568 -2;34857 -2;38444 -4;38720 -4;43792 -1;43810 -1;44082 -2;44146 -2;44858 -1;44891 -1;45009 -2;45063 -2;45082 -1;45106 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12508 B14784.33;24324 B14784.34;25309 B14784.35;31697 B14784.36;32523 B14784.37;32568 B14784.9;34857 B14784.10;38444 B14784.11;38720 B14784.12;32568 B14784.38;34857 B14784.39;38444 B14784.40;38720 B14784.41;43792 B14784.13;43810 B14784.14;44082 B14784.15;44146 B14784.16;31697 B14784.42;32523 B14784.43;44858 B14784.44;44891 B14784.45;38444 B14784.25;38720 B14784.26;45009 B14784.27;45063 B14784.28;38444 B14784.46;38720 B14784.47;45009 B14784.48;45063 B14784.49;44082 B14784.29;44146 B14784.30;45082 B14784.31;45106 B14784.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12506 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-123317) 16777216, degreeTerms% "12506 1;12507 -1;23239 -1;23609 -1;43832 -1;44801 -1;31691 -2;32517 -2;44848 -2;44883 -2;38437 -1;38713 -1;45007 -1;45061 -1;31697 -1;32523 -1;44858 -1;44891 -1;38444 -2;38720 -2;45009 -2;45063 -2;44082 -1;44146 -1;45082 -1;45106 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12507 B14784.50;23239 B14784.51;23609 B14784.52;31691 B14784.3;32517 B14784.4;31691 B14784.53;32517 B14784.54;38437 B14784.7;38713 B14784.8;31697 B14784.36;32523 B14784.37;38444 B14784.11;38720 B14784.12;38444 B14784.40;38720 B14784.41;44082 B14784.15;44146 B14784.16;43832 B14784.55;44801 B14784.56;44848 B14784.19;44883 B14784.20;44848 B14784.57;44883 B14784.58;45007 B14784.23;45061 B14784.24;44858 B14784.44;44891 B14784.45;45009 B14784.27;45063 B14784.28;45009 B14784.48;45063 B14784.49;45082 B14784.31;45106 B14784.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12511 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-259495) 33554432, degreeTerms% "12511 1;12515 -1;21751 -1;23610 -2;25300 -1;32518 -2;25303 -2;32520 -4;34855 -2;38715 -4;34859 -1;38721 -2;43811 -1;44147 -2;44802 -1;44885 -1;44886 -2;45062 -2;45064 -1;45107 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12515 B14784.33;21751 B14784.59;23610 B14784.52;25300 B14784.2;32518 B14784.4;25303 B14784.60;32520 B14784.54;34855 B14784.6;38715 B14784.8;25303 B14784.35;32520 B14784.37;34855 B14784.10;38715 B14784.12;34859 B14784.39;38721 B14784.41;43811 B14784.14;44147 B14784.16;23610 B14784.61;44802 B14784.56;32518 B14784.18;44885 B14784.20;32520 B14784.62;44886 B14784.58;38715 B14784.22;45062 B14784.24;32520 B14784.43;44886 B14784.45;38715 B14784.26;45062 B14784.28;38721 B14784.47;45064 B14784.49;44147 B14784.30;45107 B14784.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12511 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-719843) 67108864, degreeTerms% "12511 1;12512 -1;23240 -1;23610 -1;31692 -1;32518 -1;31694 -2;32520 -2;38439 -2;38715 -2;38445 -1;38721 -1;44083 -1;44147 -1;43833 -1;44802 -1;44850 -1;44885 -1;44851 -2;44886 -2;45008 -2;45062 -2;45010 -1;45064 -1;45083 -1;45107 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12512 B14784.50;23240 B14784.51;23610 B14784.52;31692 B14784.3;32518 B14784.4;31694 B14784.53;32520 B14784.54;38439 B14784.7;38715 B14784.8;31694 B14784.36;32520 B14784.37;38439 B14784.11;38715 B14784.12;38445 B14784.40;38721 B14784.41;44083 B14784.15;44147 B14784.16;43833 B14784.55;44802 B14784.56;44850 B14784.19;44885 B14784.20;44851 B14784.57;44886 B14784.58;45008 B14784.23;45062 B14784.24;44851 B14784.44;44886 B14784.45;45008 B14784.27;45062 B14784.28;45010 B14784.48;45064 B14784.49;45083 B14784.31;45107 B14784.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12511 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-700403) 67108864, degreeTerms% "12511 1;12514 -1;24301 -1;25300 -1;31692 -2;32518 -2;32554 -2;34855 -2;38439 -4;38715 -4;43793 -1;43811 -1;44083 -2;44147 -2;44850 -1;44885 -1;45008 -2;45062 -2;45083 -1;45107 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12514 B14784.33;24301 B14784.1;25300 B14784.2;31692 B14784.3;32518 B14784.4;32554 B14784.5;34855 B14784.6;38439 B14784.7;38715 B14784.8;32554 B14784.9;34855 B14784.10;38439 B14784.11;38715 B14784.12;43793 B14784.13;43811 B14784.14;44083 B14784.15;44147 B14784.16;31692 B14784.17;32518 B14784.18;44850 B14784.19;44885 B14784.20;38439 B14784.21;38715 B14784.22;45008 B14784.23;45062 B14784.24;38439 B14784.25;38715 B14784.26;45008 B14784.27;45062 B14784.28;44083 B14784.29;44147 B14784.30;45083 B14784.31;45107 B14784.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12511 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-386469) 67108864, degreeTerms% "12511 1;12513 -1;24307 -1;25303 -1;31694 -2;32520 -2;32554 -1;34855 -1;38439 -2;38715 -2;32570 -1;34859 -1;38445 -2;38721 -2;43793 -1;43811 -1;44083 -2;44147 -2;44851 -1;44886 -1;45008 -1;45062 -1;45010 -1;45064 -1;45083 -1;45107 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12513 B14784.63;24307 B14784.64;25303 B14784.60;31694 B14784.53;32520 B14784.54;32554 B14784.5;34855 B14784.6;38439 B14784.7;38715 B14784.8;32570 B14784.38;34859 B14784.39;38445 B14784.40;38721 B14784.41;43793 B14784.13;43811 B14784.14;44083 B14784.15;44147 B14784.16;31694 B14784.65;32520 B14784.62;44851 B14784.57;44886 B14784.58;38439 B14784.21;38715 B14784.22;45008 B14784.23;45062 B14784.24;38445 B14784.46;38721 B14784.47;45010 B14784.48;45064 B14784.49;44083 B14784.29;44147 B14784.30;45083 B14784.31;45107 B14784.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-386469) 67108864, degreeTerms% "12511 1;12513 -1;24307 -1;25303 -1;31694 -2;32520 -2;32554 -1;34855 -1;38439 -2;38715 -2;32570 -1;34859 -1;38445 -2;38721 -2;43793 -1;43811 -1;44083 -2;44147 -2;44851 -1;44886 -1;45008 -1;45062 -1;45010 -1;45064 -1;45083 -1;45107 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12511 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-719843) 67108864, degreeTerms% "12511 1;12512 -1;23240 -1;23610 -1;43833 -1;44802 -1;31692 -1;32518 -1;44850 -1;44885 -1;31694 -2;32520 -2;44851 -2;44886 -2;38439 -2;38715 -2;45008 -2;45062 -2;38445 -1;38721 -1;45010 -1;45064 -1;44083 -1;44147 -1;45083 -1;45107 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12512 B14784.50;23240 B14784.51;23610 B14784.52;31692 B14784.3;32518 B14784.4;31694 B14784.53;32520 B14784.54;38439 B14784.7;38715 B14784.8;31694 B14784.36;32520 B14784.37;38439 B14784.11;38715 B14784.12;38445 B14784.40;38721 B14784.41;44083 B14784.15;44147 B14784.16;43833 B14784.55;44802 B14784.56;44850 B14784.19;44885 B14784.20;44851 B14784.57;44886 B14784.58;45008 B14784.23;45062 B14784.24;44851 B14784.44;44886 B14784.45;45008 B14784.27;45062 B14784.28;45010 B14784.48;45064 B14784.49;45083 B14784.31;45107 B14784.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12516 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-373685) 33554432, degreeTerms% "12516 1;12520 -1;22181 -1;23666 -1;25362 -1;32642 -2;28287 -1;32698 -1;38722 -1;28533 -1;33336 -1;35250 -1;39189 -2;38287 -1;43921 -1;44178 -1;32174 -1;43854 -1;35283 -1;43959 -2;38343 -1;39261 -1;44225 -1;40961 -1;45108 -1;41568 -1;45226 -2;45150 -1;45256 -1;45283 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12520 B14784.66;22181 B14784.67;23666 B14784.68;25362 B14784.69;32642 B14784.70;28287 B14784.71;32642 B14784.72;32698 B14784.73;38722 B14784.74;28533 B14784.75;33336 B14784.76;35250 B14784.77;39189 B14784.78;38287 B14784.79;39189 B14784.80;43921 B14784.81;44178 B14784.82;32174 B14784.83;43854 B14784.84;35283 B14784.85;43959 B14784.86;38343 B14784.87;43959 B14784.88;39261 B14784.89;44225 B14784.90;40961 B14784.91;45108 B14784.92;41568 B14784.93;45226 B14784.94;45150 B14784.95;45226 B14784.96;45256 B14784.97;45283 B14784.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12516 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-373685) 33554432, degreeTerms% "12516 1;12520 -1;22181 -1;23666 -1;28287 -1;32642 -2;25362 -1;32698 -1;38722 -1;28533 -1;33336 -1;38287 -1;39189 -2;35250 -1;43921 -1;44178 -1;32174 -1;43854 -1;38343 -1;43959 -2;35283 -1;39261 -1;44225 -1;40961 -1;45108 -1;45150 -1;45226 -2;41568 -1;45256 -1;45283 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12520 B14784.66;22181 B14784.67;23666 B14784.68;25362 B14784.69;32642 B14784.70;28287 B14784.71;32642 B14784.72;32698 B14784.73;38722 B14784.74;28533 B14784.75;33336 B14784.76;35250 B14784.77;39189 B14784.78;38287 B14784.79;39189 B14784.80;43921 B14784.81;44178 B14784.82;32174 B14784.83;43854 B14784.84;35283 B14784.85;43959 B14784.86;38343 B14784.87;43959 B14784.88;39261 B14784.89;44225 B14784.90;40961 B14784.91;45108 B14784.92;41568 B14784.93;45226 B14784.94;45150 B14784.95;45226 B14784.96;45256 B14784.97;45283 B14784.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12516 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-404213) 33554432, degreeTerms% "12516 1;12519 -1;22220 -1;25362 -1;28287 -1;32642 -1;23685 -1;32698 -2;38722 -1;32200 -1;35250 -1;38287 -1;39189 -1;43834 -1;43921 -2;44178 -1;28587 -1;35283 -1;38343 -1;43959 -1;33373 -1;39261 -2;44225 -1;40986 -1;41568 -1;45150 -1;45226 -1;45126 -1;45256 -2;45283 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12519 B14784.66;22220 B14784.99;25362 B14784.69;28287 B14784.100;32642 B14784.70;23685 B14784.101;32698 B14784.73;32698 B14784.102;38722 B14784.74;32200 B14784.103;35250 B14784.77;38287 B14784.104;39189 B14784.78;43834 B14784.105;43921 B14784.81;43921 B14784.106;44178 B14784.82;28587 B14784.107;35283 B14784.85;38343 B14784.108;43959 B14784.86;33373 B14784.109;39261 B14784.89;39261 B14784.110;44225 B14784.90;40986 B14784.111;41568 B14784.93;45150 B14784.112;45226 B14784.94;45126 B14784.113;45256 B14784.97;45256 B14784.114;45283 B14784.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12516 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-404213) 33554432, degreeTerms% "12516 1;12519 -1;22220 -1;28287 -1;25362 -1;32642 -1;23685 -1;32698 -2;38722 -1;32200 -1;38287 -1;35250 -1;39189 -1;43834 -1;43921 -2;44178 -1;28587 -1;38343 -1;35283 -1;43959 -1;33373 -1;39261 -2;44225 -1;40986 -1;45150 -1;41568 -1;45226 -1;45126 -1;45256 -2;45283 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12519 B14784.66;22220 B14784.99;25362 B14784.69;28287 B14784.100;32642 B14784.70;23685 B14784.101;32698 B14784.73;32698 B14784.102;38722 B14784.74;32200 B14784.103;35250 B14784.77;38287 B14784.104;39189 B14784.78;43834 B14784.105;43921 B14784.81;43921 B14784.106;44178 B14784.82;28587 B14784.107;35283 B14784.85;38343 B14784.108;43959 B14784.86;33373 B14784.109;39261 B14784.89;39261 B14784.110;44225 B14784.90;40986 B14784.111;41568 B14784.93;45150 B14784.112;45226 B14784.94;45126 B14784.113;45256 B14784.97;45256 B14784.114;45283 B14784.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12516 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1007861) 67108864, degreeTerms% "12516 1;12518 -1;25852 -1;28533 -2;33336 -1;32200 -2;35250 -2;38287 -2;39189 -2;43834 -1;43921 -2;44178 -1;37220 -1;40961 -2;45108 -1;40986 -2;41568 -2;45150 -2;45226 -2;45126 -1;45256 -2;45283 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12518 B14784.115;25852 B14784.116;28533 B14784.75;28533 B14784.117;33336 B14784.76;32200 B14784.103;35250 B14784.77;38287 B14784.104;39189 B14784.78;32200 B14784.118;38287 B14784.79;35250 B14784.119;39189 B14784.80;43834 B14784.105;43921 B14784.81;43921 B14784.106;44178 B14784.82;37220 B14784.120;40961 B14784.91;40961 B14784.121;45108 B14784.92;40986 B14784.111;41568 B14784.93;45150 B14784.112;45226 B14784.94;40986 B14784.122;45150 B14784.95;41568 B14784.123;45226 B14784.96;45126 B14784.113;45256 B14784.97;45256 B14784.114;45283 B14784.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12516 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-726539) 67108864, degreeTerms% "12516 1;12517 -1;25864 -1;32174 -2;43854 -1;28587 -2;35283 -2;38343 -2;43959 -2;33373 -1;39261 -2;44225 -1;37220 -1;40961 -2;45108 -1;40986 -2;41568 -2;45150 -2;45226 -2;45126 -1;45256 -2;45283 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12517 B14784.115;25864 B14784.124;32174 B14784.83;32174 B14784.125;43854 B14784.84;28587 B14784.107;35283 B14784.85;38343 B14784.108;43959 B14784.86;28587 B14784.126;38343 B14784.87;35283 B14784.127;43959 B14784.88;33373 B14784.109;39261 B14784.89;39261 B14784.110;44225 B14784.90;37220 B14784.120;40961 B14784.91;40961 B14784.121;45108 B14784.92;40986 B14784.111;41568 B14784.93;45150 B14784.112;45226 B14784.94;40986 B14784.122;45150 B14784.95;41568 B14784.123;45226 B14784.96;45126 B14784.113;45256 B14784.97;45256 B14784.114;45283 B14784.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14784
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14800

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12521 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-441821) 33554432, degreeTerms% "12521 1;12527 -1;22182 -1;23667 -1;25363 -1;32643 -1;28282 -1;32646 -1;32683 -1;38723 -1;28534 -1;33337 -1;35252 -1;39191 -1;38288 -1;39193 -1;43922 -1;44180 -1;32166 -1;43844 -1;35280 -1;43950 -1;38304 -1;43935 -1;39236 -1;44205 -1;40963 -1;45110 -1;41569 -1;45227 -1;45153 -1;45229 -1;45249 -1;45284 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12527 B14784.115;22182 B14784.67;23667 B14784.68;25363 B14784.69;32643 B14784.70;28282 B14784.71;32646 B14784.72;32683 B14784.73;38723 B14784.74;28534 B14784.75;33337 B14784.76;35252 B14784.77;39191 B14784.78;38288 B14784.79;39193 B14784.80;43922 B14784.81;44180 B14784.82;32166 B14784.83;43844 B14784.128;35280 B14784.85;43950 B14784.86;38304 B14784.87;43935 B14784.88;39236 B14784.89;44205 B14784.129;40963 B14784.91;45110 B14784.92;41569 B14784.93;45227 B14784.94;45153 B14784.95;45229 B14784.96;45249 B14784.97;45284 B14784.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12521 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-415011) 16777216, degreeTerms% "12521 1;12526 -1;22185 -1;23667 -1;28293 -1;32643 -1;25366 -1;32646 -1;32659 -1;38723 -1;28540 -1;33337 -1;38291 -1;39191 -1;35254 -1;39193 -1;43924 -1;44180 -1;32180 -1;43844 -1;38328 -1;43950 -1;35269 -1;43935 -1;39219 -1;44205 -1;40967 -1;45110 -1;45151 -1;45227 -1;41570 -1;45229 -1;45238 -1;45284 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12526 B14784.115;22185 B14784.130;23667 B14784.68;28293 B14784.100;32643 B14784.70;25366 B14784.131;32646 B14784.72;32659 B14784.102;38723 B14784.74;28540 B14784.117;33337 B14784.76;38291 B14784.104;39191 B14784.78;35254 B14784.119;39193 B14784.80;43924 B14784.106;44180 B14784.82;32180 B14784.125;43844 B14784.128;38328 B14784.108;43950 B14784.86;35269 B14784.127;43935 B14784.88;39219 B14784.110;44205 B14784.129;40967 B14784.121;45110 B14784.92;45151 B14784.112;45227 B14784.94;41570 B14784.123;45229 B14784.96;45238 B14784.114;45284 B14784.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12521 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (94705) 8388608, degreeTerms% "12521 1;12525 -1;22213 -1;25363 -1;28293 -1;32643 -1;23675 -1;32683 -1;32659 -1;38723 -1;32202 -1;35252 -1;38291 -1;39191 -1;43835 -1;43922 -1;43924 -1;44180 -1;28584 -1;35280 -1;38328 -1;43950 -1;33352 -1;39236 -1;39219 -1;44205 -1;40981 -1;41569 -1;45151 -1;45227 -1;45121 -1;45249 -1;45238 -1;45284 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12525 B14784.115;22213 B14784.99;25363 B14784.69;28293 B14784.100;32643 B14784.70;23675 B14784.132;32683 B14784.73;32659 B14784.102;38723 B14784.74;32202 B14784.103;35252 B14784.77;38291 B14784.104;39191 B14784.78;43835 B14784.105;43922 B14784.81;43924 B14784.106;44180 B14784.82;28584 B14784.107;35280 B14784.85;38328 B14784.108;43950 B14784.86;33352 B14784.133;39236 B14784.89;39219 B14784.110;44205 B14784.129;40981 B14784.111;41569 B14784.93;45151 B14784.112;45227 B14784.94;45121 B14784.134;45249 B14784.97;45238 B14784.114;45284 B14784.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12521 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-30491) 67108864, degreeTerms% "12521 1;12524 -1;22195 -1;28282 -1;25366 -1;32646 -1;23675 -1;32683 -1;32659 -1;38723 -1;32170 -1;38288 -1;35254 -1;39193 -1;43835 -1;43922 -1;43924 -1;44180 -1;28551 -1;38304 -1;35269 -1;43935 -1;33352 -1;39236 -1;39219 -1;44205 -1;40974 -1;45153 -1;41570 -1;45229 -1;45121 -1;45249 -1;45238 -1;45284 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12524 B14784.115;22195 B14784.135;28282 B14784.71;25366 B14784.131;32646 B14784.72;23675 B14784.132;32683 B14784.73;32659 B14784.102;38723 B14784.74;32170 B14784.118;38288 B14784.79;35254 B14784.119;39193 B14784.80;43835 B14784.105;43922 B14784.81;43924 B14784.106;44180 B14784.82;28551 B14784.126;38304 B14784.87;35269 B14784.127;43935 B14784.88;33352 B14784.133;39236 B14784.89;39219 B14784.110;44205 B14784.129;40974 B14784.122;45153 B14784.95;41570 B14784.123;45229 B14784.96;45121 B14784.134;45249 B14784.97;45238 B14784.114;45284 B14784.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12521 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (101507) 67108864, degreeTerms% "12521 1;12523 -1;25853 -1;28534 -1;28540 -1;33337 -1;32202 -1;35252 -1;38291 -1;39191 -1;32170 -1;38288 -1;35254 -1;39193 -1;43835 -1;43922 -1;43924 -1;44180 -1;37221 -1;40963 -1;40967 -1;45110 -1;40981 -1;41569 -1;45151 -1;45227 -1;40974 -1;45153 -1;41570 -1;45229 -1;45121 -1;45249 -1;45238 -1;45284 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12523 B14784.115;25853 B14784.116;28534 B14784.75;28540 B14784.117;33337 B14784.76;32202 B14784.103;35252 B14784.77;38291 B14784.104;39191 B14784.78;32170 B14784.118;38288 B14784.79;35254 B14784.119;39193 B14784.80;43835 B14784.105;43922 B14784.81;43924 B14784.106;44180 B14784.82;37221 B14784.120;40963 B14784.91;40967 B14784.121;45110 B14784.92;40981 B14784.111;41569 B14784.93;45151 B14784.112;45227 B14784.94;40974 B14784.122;45153 B14784.95;41570 B14784.123;45229 B14784.96;45121 B14784.134;45249 B14784.97;45238 B14784.114;45284 B14784.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12521 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-31259) 4194304, degreeTerms% "12521 1;12522 -1;25860 -1;32166 -1;32180 -1;43844 -1;28584 -1;35280 -1;38328 -1;43950 -1;28551 -1;38304 -1;35269 -1;43935 -1;33352 -1;39236 -1;39219 -1;44205 -1;37221 -1;40963 -1;40967 -1;45110 -1;40981 -1;41569 -1;45151 -1;45227 -1;40974 -1;45153 -1;41570 -1;45229 -1;45121 -1;45249 -1;45238 -1;45284 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12522 B14784.115;25860 B14784.136;32166 B14784.83;32180 B14784.125;43844 B14784.128;28584 B14784.107;35280 B14784.85;38328 B14784.108;43950 B14784.86;28551 B14784.126;38304 B14784.87;35269 B14784.127;43935 B14784.88;33352 B14784.133;39236 B14784.89;39219 B14784.110;44205 B14784.129;37221 B14784.120;40963 B14784.91;40967 B14784.121;45110 B14784.92;40981 B14784.111;41569 B14784.93;45151 B14784.112;45227 B14784.94;40974 B14784.122;45153 B14784.95;41570 B14784.123;45229 B14784.96;45121 B14784.134;45249 B14784.97;45238 B14784.114;45284 B14784.98"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12528 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1025405) 33554432, degreeTerms% "12528 1;12534 -1;22183 -1;23668 -1;25364 -1;32645 -1;28288 -1;32648 -1;32699 -1;38725 -1;28535 -1;33339 -1;35251 -1;39192 -1;38290 -1;39195 -1;43923 -1;44181 -1;32157 -1;43855 -1;35276 -1;43961 -1;38339 -1;43963 -1;39254 -1;44226 -1;40955 -1;45111 -1;41548 -1;45228 -1;45154 -1;45230 -1;45257 -1;45285 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12534 B14784.115;22183 B14784.67;23668 B14784.68;25364 B14784.69;32645 B14784.70;28288 B14784.71;32648 B14784.72;32699 B14784.73;38725 B14784.74;28535 B14784.75;33339 B14784.76;35251 B14784.77;39192 B14784.78;38290 B14784.79;39195 B14784.80;43923 B14784.81;44181 B14784.82;32157 B14784.83;43855 B14784.84;35276 B14784.85;43961 B14784.86;38339 B14784.87;43963 B14784.88;39254 B14784.89;44226 B14784.90;40955 B14784.91;45111 B14784.92;41548 B14784.93;45228 B14784.94;45154 B14784.95;45230 B14784.96;45257 B14784.97;45285 B14784.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12528 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-10017) 524288, degreeTerms% "12528 1;12533 -1;22186 -1;23668 -1;28294 -1;32645 -1;25370 -1;32648 -1;32701 -1;38725 -1;28541 -1;33339 -1;38292 -1;39192 -1;35257 -1;39195 -1;43925 -1;44181 -1;32176 -1;43855 -1;38345 -1;43961 -1;35285 -1;43963 -1;39263 -1;44226 -1;40969 -1;45111 -1;45152 -1;45228 -1;41575 -1;45230 -1;45258 -1;45285 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12533 B14784.115;22186 B14784.130;23668 B14784.68;28294 B14784.100;32645 B14784.70;25370 B14784.131;32648 B14784.72;32701 B14784.102;38725 B14784.74;28541 B14784.117;33339 B14784.76;38292 B14784.104;39192 B14784.78;35257 B14784.119;39195 B14784.80;43925 B14784.106;44181 B14784.82;32176 B14784.125;43855 B14784.84;38345 B14784.108;43961 B14784.86;35285 B14784.127;43963 B14784.88;39263 B14784.110;44226 B14784.90;40969 B14784.121;45111 B14784.92;45152 B14784.112;45228 B14784.94;41575 B14784.123;45230 B14784.96;45258 B14784.114;45285 B14784.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12528 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1520289) 33554432, degreeTerms% "12528 1;12532 -1;22221 -1;25364 -1;28294 -1;32645 -1;23686 -1;32699 -1;32701 -1;38725 -1;32201 -1;35251 -1;38292 -1;39192 -1;43836 -1;43923 -1;43925 -1;44181 -1;28572 -1;35276 -1;38345 -1;43961 -1;33370 -1;39254 -1;39263 -1;44226 -1;40978 -1;41548 -1;45152 -1;45228 -1;45127 -1;45257 -1;45258 -1;45285 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12532 B14784.115;22221 B14784.99;25364 B14784.69;28294 B14784.100;32645 B14784.70;23686 B14784.101;32699 B14784.73;32701 B14784.102;38725 B14784.74;32201 B14784.103;35251 B14784.77;38292 B14784.104;39192 B14784.78;43836 B14784.105;43923 B14784.81;43925 B14784.106;44181 B14784.82;28572 B14784.107;35276 B14784.85;38345 B14784.108;43961 B14784.86;33370 B14784.109;39254 B14784.89;39263 B14784.110;44226 B14784.90;40978 B14784.111;41548 B14784.93;45152 B14784.112;45228 B14784.94;45127 B14784.137;45257 B14784.97;45258 B14784.114;45285 B14784.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12528 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1156515) 33554432, degreeTerms% "12528 1;12531 -1;22222 -1;28288 -1;25370 -1;32648 -1;23686 -1;32699 -1;32701 -1;38725 -1;32203 -1;38290 -1;35257 -1;39195 -1;43836 -1;43923 -1;43925 -1;44181 -1;28577 -1;38339 -1;35285 -1;43963 -1;33370 -1;39254 -1;39263 -1;44226 -1;40987 -1;45154 -1;41575 -1;45230 -1;45127 -1;45257 -1;45258 -1;45285 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12531 B14784.115;22222 B14784.135;28288 B14784.71;25370 B14784.131;32648 B14784.72;23686 B14784.101;32699 B14784.73;32701 B14784.102;38725 B14784.74;32203 B14784.118;38290 B14784.79;35257 B14784.119;39195 B14784.80;43836 B14784.105;43923 B14784.81;43925 B14784.106;44181 B14784.82;28577 B14784.126;38339 B14784.87;35285 B14784.127;43963 B14784.88;33370 B14784.109;39254 B14784.89;39263 B14784.110;44226 B14784.90;40987 B14784.122;45154 B14784.95;41575 B14784.123;45230 B14784.96;45127 B14784.137;45257 B14784.97;45258 B14784.114;45285 B14784.98"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12528 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-748709) 33554432, degreeTerms% "12528 1;12530 -1;25854 -1;28535 -1;28541 -1;33339 -1;32201 -1;35251 -1;38292 -1;39192 -1;32203 -1;38290 -1;35257 -1;39195 -1;43836 -1;43923 -1;43925 -1;44181 -1;37214 -1;40955 -1;40969 -1;45111 -1;40978 -1;41548 -1;45152 -1;45228 -1;40987 -1;45154 -1;41575 -1;45230 -1;45127 -1;45257 -1;45258 -1;45285 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12530 B14784.115;25854 B14784.116;28535 B14784.75;28541 B14784.117;33339 B14784.76;32201 B14784.103;35251 B14784.77;38292 B14784.104;39192 B14784.78;32203 B14784.118;38290 B14784.79;35257 B14784.119;39195 B14784.80;43836 B14784.105;43923 B14784.81;43925 B14784.106;44181 B14784.82;37214 B14784.138;40955 B14784.91;40969 B14784.121;45111 B14784.92;40978 B14784.111;41548 B14784.93;45152 B14784.112;45228 B14784.94;40987 B14784.122;45154 B14784.95;41575 B14784.123;45230 B14784.96;45127 B14784.137;45257 B14784.97;45258 B14784.114;45285 B14784.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12528 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3308199) 67108864, degreeTerms% "12528 1;12529 -1;25846 -1;32157 -1;32176 -1;43855 -1;28572 -1;35276 -1;38345 -1;43961 -1;28577 -1;38339 -1;35285 -1;43963 -1;33370 -1;39254 -1;39263 -1;44226 -1;37214 -1;40955 -1;40969 -1;45111 -1;40978 -1;41548 -1;45152 -1;45228 -1;40987 -1;45154 -1;41575 -1;45230 -1;45127 -1;45257 -1;45258 -1;45285 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12529 B14784.115;25846 B14784.124;32157 B14784.83;32176 B14784.125;43855 B14784.84;28572 B14784.107;35276 B14784.85;38345 B14784.108;43961 B14784.86;28577 B14784.126;38339 B14784.87;35285 B14784.127;43963 B14784.88;33370 B14784.109;39254 B14784.89;39263 B14784.110;44226 B14784.90;37214 B14784.138;40955 B14784.91;40969 B14784.121;45111 B14784.92;40978 B14784.111;41548 B14784.93;45152 B14784.112;45228 B14784.94;40987 B14784.122;45154 B14784.95;41575 B14784.123;45230 B14784.96;45127 B14784.137;45257 B14784.97;45258 B14784.114;45285 B14784.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12535 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-733799) 67108864, degreeTerms% "12535 1;12537 -1;22187 -1;23669 -1;25367 -1;32649 -3;28290 -1;38726 -1;28542 -1;33342 -1;35255 -2;39198 -3;38294 -2;43926 -3;44184 -2;32178 -1;43837 -1;40968 -1;45115 -1;41571 -1;45231 -3;45155 -1;45286 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12537 B14784.139;22187 B14784.67;23669 B14784.68;25367 B14784.69;32649 B14784.70;28290 B14784.71;32649 B14784.72;32649 B14784.73;38726 B14784.74;28542 B14784.75;33342 B14784.76;35255 B14784.77;39198 B14784.78;38294 B14784.79;39198 B14784.80;43926 B14784.81;44184 B14784.82;32178 B14784.83;43837 B14784.84;35255 B14784.85;43926 B14784.86;38294 B14784.87;43926 B14784.88;39198 B14784.89;44184 B14784.90;40968 B14784.91;45115 B14784.92;41571 B14784.93;45231 B14784.94;45155 B14784.95;45231 B14784.96;45231 B14784.97;45286 B14784.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12535 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-733799) 67108864, degreeTerms% "12535 1;12537 -1;22187 -1;23669 -1;28290 -1;32649 -3;25367 -1;38726 -1;28542 -1;33342 -1;38294 -2;39198 -3;35255 -2;43926 -3;44184 -2;32178 -1;43837 -1;40968 -1;45115 -1;45155 -1;45231 -3;41571 -1;45286 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12537 B14784.139;22187 B14784.67;23669 B14784.68;25367 B14784.69;32649 B14784.70;28290 B14784.71;32649 B14784.72;32649 B14784.73;38726 B14784.74;28542 B14784.75;33342 B14784.76;35255 B14784.77;39198 B14784.78;38294 B14784.79;39198 B14784.80;43926 B14784.81;44184 B14784.82;32178 B14784.83;43837 B14784.84;35255 B14784.85;43926 B14784.86;38294 B14784.87;43926 B14784.88;39198 B14784.89;44184 B14784.90;40968 B14784.91;45115 B14784.92;41571 B14784.93;45231 B14784.94;45155 B14784.95;45231 B14784.96;45231 B14784.97;45286 B14784.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12535 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-733799) 67108864, degreeTerms% "12535 1;12537 -1;22187 -1;25367 -1;28290 -1;32649 -3;23669 -1;38726 -1;32178 -1;35255 -2;38294 -2;39198 -3;43837 -1;43926 -3;44184 -2;28542 -1;33342 -1;40968 -1;41571 -1;45155 -1;45231 -3;45115 -1;45286 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12537 B14784.139;22187 B14784.67;23669 B14784.68;25367 B14784.69;32649 B14784.70;28290 B14784.71;32649 B14784.72;32649 B14784.73;38726 B14784.74;28542 B14784.75;33342 B14784.76;35255 B14784.77;39198 B14784.78;38294 B14784.79;39198 B14784.80;43926 B14784.81;44184 B14784.82;32178 B14784.83;43837 B14784.84;35255 B14784.85;43926 B14784.86;38294 B14784.87;43926 B14784.88;39198 B14784.89;44184 B14784.90;40968 B14784.91;45115 B14784.92;41571 B14784.93;45231 B14784.94;45155 B14784.95;45231 B14784.96;45231 B14784.97;45286 B14784.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12535 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-733799) 67108864, degreeTerms% "12535 1;12537 -1;22187 -1;28290 -1;25367 -1;32649 -3;23669 -1;38726 -1;32178 -1;38294 -2;35255 -2;39198 -3;43837 -1;43926 -3;44184 -2;28542 -1;33342 -1;40968 -1;45155 -1;41571 -1;45231 -3;45115 -1;45286 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12537 B14784.139;22187 B14784.67;23669 B14784.68;25367 B14784.69;32649 B14784.70;28290 B14784.71;32649 B14784.72;32649 B14784.73;38726 B14784.74;28542 B14784.75;33342 B14784.76;35255 B14784.77;39198 B14784.78;38294 B14784.79;39198 B14784.80;43926 B14784.81;44184 B14784.82;32178 B14784.83;43837 B14784.84;35255 B14784.85;43926 B14784.86;38294 B14784.87;43926 B14784.88;39198 B14784.89;44184 B14784.90;40968 B14784.91;45115 B14784.92;41571 B14784.93;45231 B14784.94;45155 B14784.95;45231 B14784.96;45231 B14784.97;45286 B14784.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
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

end EN.Certificate.ReplayDegreeRows.Rows14800
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14816

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12535 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (637065) 67108864, degreeTerms% "12535 1;12536 -1;25855 -1;28542 -2;33342 -1;32178 -2;35255 -2;38294 -2;39198 -2;43837 -1;43926 -2;44184 -1;37222 -1;40968 -4;45115 -2;41571 -2;45155 -2;45231 -4;45286 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12536 B14784.140;25855 B14784.116;28542 B14784.75;28542 B14784.117;33342 B14784.76;32178 B14784.103;35255 B14784.77;38294 B14784.104;39198 B14784.78;32178 B14784.118;38294 B14784.79;35255 B14784.119;39198 B14784.80;43837 B14784.105;43926 B14784.81;43926 B14784.106;44184 B14784.82;37222 B14784.120;40968 B14784.91;40968 B14784.121;45115 B14784.92;40968 B14784.141;41571 B14784.93;45155 B14784.112;45231 B14784.94;40968 B14784.142;45155 B14784.95;41571 B14784.123;45231 B14784.96;45115 B14784.143;45231 B14784.97;45231 B14784.114;45286 B14784.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12535 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (637065) 67108864, degreeTerms% "12535 1;12536 -1;25855 -1;32178 -2;43837 -1;28542 -2;35255 -2;38294 -2;43926 -2;33342 -1;39198 -2;44184 -1;37222 -1;40968 -4;45115 -2;41571 -2;45155 -2;45231 -4;45286 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12536 B14784.140;25855 B14784.116;28542 B14784.75;28542 B14784.117;33342 B14784.76;32178 B14784.103;35255 B14784.77;38294 B14784.104;39198 B14784.78;32178 B14784.118;38294 B14784.79;35255 B14784.119;39198 B14784.80;43837 B14784.105;43926 B14784.81;43926 B14784.106;44184 B14784.82;37222 B14784.120;40968 B14784.91;40968 B14784.121;45115 B14784.92;40968 B14784.141;41571 B14784.93;45155 B14784.112;45231 B14784.94;40968 B14784.142;45155 B14784.95;41571 B14784.123;45231 B14784.96;45115 B14784.143;45231 B14784.97;45231 B14784.114;45286 B14784.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12538 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-324721) 67108864, degreeTerms% "12538 1;12544 -1;22188 -1;23670 -1;25368 -1;32650 -1;28295 -1;32652 -1;32676 -1;38728 -1;28537 -1;33340 -1;35253 -1;39196 -1;38296 -1;39200 -1;43927 -1;44185 -1;32179 -1;43850 -1;35262 -1;43944 -1;38334 -1;43955 -1;39228 -1;44213 -1;40964 -1;45114 -1;41553 -1;45232 -1;45157 -1;45233 -1;45244 -1;45287 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12544 B14784.115;22188 B14784.67;23670 B14784.68;25368 B14784.69;32650 B14784.70;28295 B14784.71;32652 B14784.72;32676 B14784.73;38728 B14784.74;28537 B14784.75;33340 B14784.76;35253 B14784.77;39196 B14784.78;38296 B14784.79;39200 B14784.80;43927 B14784.81;44185 B14784.82;32179 B14784.83;43850 B14784.84;35262 B14784.85;43944 B14784.86;38334 B14784.87;43955 B14784.88;39228 B14784.89;44213 B14784.90;40964 B14784.91;45114 B14784.92;41553 B14784.144;45232 B14784.94;45157 B14784.95;45233 B14784.96;45244 B14784.97;45287 B14784.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12538 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-770903) 67108864, degreeTerms% "12538 1;12543 -1;22189 -1;23670 -1;28291 -1;32650 -1;25371 -1;32652 -1;32694 -1;38728 -1;28538 -1;33340 -1;38293 -1;39196 -1;35256 -1;39200 -1;43929 -1;44185 -1;32181 -1;43850 -1;38321 -1;43944 -1;35287 -1;43955 -1;39249 -1;44213 -1;40966 -1;45114 -1;45156 -1;45232 -1;41573 -1;45233 -1;45253 -1;45287 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12543 B14784.115;22189 B14784.130;23670 B14784.68;28291 B14784.100;32650 B14784.70;25371 B14784.131;32652 B14784.72;32694 B14784.102;38728 B14784.74;28538 B14784.117;33340 B14784.76;38293 B14784.104;39196 B14784.78;35256 B14784.119;39200 B14784.80;43929 B14784.106;44185 B14784.82;32181 B14784.125;43850 B14784.84;38321 B14784.108;43944 B14784.86;35287 B14784.127;43955 B14784.88;39249 B14784.110;44213 B14784.90;40966 B14784.121;45114 B14784.92;45156 B14784.112;45232 B14784.94;41573 B14784.123;45233 B14784.96;45253 B14784.114;45287 B14784.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12538 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-982035) 67108864, degreeTerms% "12538 1;12542 -1;22202 -1;25368 -1;28291 -1;32650 -1;23682 -1;32676 -1;32694 -1;38728 -1;32161 -1;35253 -1;38293 -1;39196 -1;43838 -1;43927 -1;43929 -1;44185 -1;28559 -1;35262 -1;38321 -1;43944 -1;33366 -1;39228 -1;39249 -1;44213 -1;40959 -1;41553 -1;45156 -1;45232 -1;45125 -1;45244 -1;45253 -1;45287 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12542 B14784.115;22202 B14784.99;25368 B14784.69;28291 B14784.100;32650 B14784.70;23682 B14784.101;32676 B14784.73;32694 B14784.102;38728 B14784.74;32161 B14784.103;35253 B14784.77;38293 B14784.104;39196 B14784.78;43838 B14784.105;43927 B14784.81;43929 B14784.106;44185 B14784.82;28559 B14784.107;35262 B14784.85;38321 B14784.108;43944 B14784.86;33366 B14784.109;39228 B14784.89;39249 B14784.110;44213 B14784.90;40959 B14784.111;41553 B14784.144;45156 B14784.112;45232 B14784.94;45125 B14784.137;45244 B14784.97;45253 B14784.114;45287 B14784.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12538 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (85723) 67108864, degreeTerms% "12538 1;12541 -1;22217 -1;28295 -1;25371 -1;32652 -1;23682 -1;32676 -1;32694 -1;38728 -1;32191 -1;38296 -1;35256 -1;39200 -1;43838 -1;43927 -1;43929 -1;44185 -1;28586 -1;38334 -1;35287 -1;43955 -1;33366 -1;39228 -1;39249 -1;44213 -1;40989 -1;45157 -1;41573 -1;45233 -1;45125 -1;45244 -1;45253 -1;45287 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12541 B14784.115;22217 B14784.135;28295 B14784.71;25371 B14784.131;32652 B14784.72;23682 B14784.101;32676 B14784.73;32694 B14784.102;38728 B14784.74;32191 B14784.118;38296 B14784.79;35256 B14784.119;39200 B14784.80;43838 B14784.105;43927 B14784.81;43929 B14784.106;44185 B14784.82;28586 B14784.126;38334 B14784.87;35287 B14784.127;43955 B14784.88;33366 B14784.109;39228 B14784.89;39249 B14784.110;44213 B14784.90;40989 B14784.122;45157 B14784.95;41573 B14784.123;45233 B14784.96;45125 B14784.137;45244 B14784.97;45253 B14784.114;45287 B14784.98"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12538 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (156119) 67108864, degreeTerms% "12538 1;12540 -1;25841 -1;28537 -1;28538 -1;33340 -1;32161 -1;35253 -1;38293 -1;39196 -1;32191 -1;38296 -1;35256 -1;39200 -1;43838 -1;43927 -1;43929 -1;44185 -1;37211 -1;40964 -1;40966 -1;45114 -1;40959 -1;41553 -1;45156 -1;45232 -1;40989 -1;45157 -1;41573 -1;45233 -1;45125 -1;45244 -1;45253 -1;45287 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12540 B14784.115;25841 B14784.116;28537 B14784.75;28538 B14784.117;33340 B14784.76;32161 B14784.103;35253 B14784.77;38293 B14784.104;39196 B14784.78;32191 B14784.118;38296 B14784.79;35256 B14784.119;39200 B14784.80;43838 B14784.105;43927 B14784.81;43929 B14784.106;44185 B14784.82;37211 B14784.120;40964 B14784.91;40966 B14784.121;45114 B14784.92;40959 B14784.111;41553 B14784.144;45156 B14784.112;45232 B14784.94;40989 B14784.122;45157 B14784.95;41573 B14784.123;45233 B14784.96;45125 B14784.137;45244 B14784.97;45253 B14784.114;45287 B14784.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12538 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-24745) 2097152, degreeTerms% "12538 1;12539 -1;25863 -1;32179 -1;32181 -1;43850 -1;28559 -1;35262 -1;38321 -1;43944 -1;28586 -1;38334 -1;35287 -1;43955 -1;33366 -1;39228 -1;39249 -1;44213 -1;37211 -1;40964 -1;40966 -1;45114 -1;40959 -1;41553 -1;45156 -1;45232 -1;40989 -1;45157 -1;41573 -1;45233 -1;45125 -1;45244 -1;45253 -1;45287 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12539 B14784.115;25863 B14784.124;32179 B14784.83;32181 B14784.125;43850 B14784.84;28559 B14784.107;35262 B14784.85;38321 B14784.108;43944 B14784.86;28586 B14784.126;38334 B14784.87;35287 B14784.127;43955 B14784.88;33366 B14784.109;39228 B14784.89;39249 B14784.110;44213 B14784.90;37211 B14784.120;40964 B14784.91;40966 B14784.121;45114 B14784.92;40959 B14784.111;41553 B14784.144;45156 B14784.112;45232 B14784.94;40989 B14784.122;45157 B14784.95;41573 B14784.123;45233 B14784.96;45125 B14784.137;45244 B14784.97;45253 B14784.114;45287 B14784.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12545 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-822425) 67108864, degreeTerms% "12545 1;12547 -1;22190 -1;23671 -1;25372 -1;32653 -1;28281 -1;32680 -2;38729 -1;28543 -1;33343 -1;35265 -1;39212 -1;38298 -2;39231 -2;43930 -2;44198 -2;32165 -1;43840 -1;35279 -1;43948 -1;40971 -1;45116 -1;41576 -1;45234 -1;45167 -1;45247 -2;45288 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12547 B14784.139;22190 B14784.67;23671 B14784.68;25372 B14784.69;32653 B14784.70;28281 B14784.71;32680 B14784.72;32680 B14784.73;38729 B14784.74;28543 B14784.75;33343 B14784.76;35265 B14784.77;39212 B14784.78;38298 B14784.79;39231 B14784.80;43930 B14784.81;44198 B14784.82;32165 B14784.83;43840 B14784.128;35279 B14784.85;43948 B14784.86;38298 B14784.87;43930 B14784.88;39231 B14784.89;44198 B14784.129;40971 B14784.145;45116 B14784.92;41576 B14784.93;45234 B14784.94;45167 B14784.95;45247 B14784.96;45247 B14784.97;45288 B14784.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12545 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1094599) 67108864, degreeTerms% "12545 1;12548 -1;22211 -1;23671 -1;28308 -1;32653 -2;25372 -1;32680 -1;38729 -1;28582 -1;33343 -1;38325 -2;39212 -2;35279 -1;39231 -1;43948 -2;44198 -2;32207 -1;43840 -1;35265 -1;43930 -1;40980 -1;45116 -1;45158 -1;45234 -2;41576 -1;45247 -1;45288 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12548 B14784.139;22211 B14784.130;23671 B14784.68;28308 B14784.100;32653 B14784.70;25372 B14784.146;32680 B14784.72;32653 B14784.102;38729 B14784.74;28582 B14784.117;33343 B14784.76;38325 B14784.104;39212 B14784.78;35279 B14784.119;39231 B14784.80;43948 B14784.106;44198 B14784.82;32207 B14784.125;43840 B14784.128;38325 B14784.108;43948 B14784.86;35265 B14784.127;43930 B14784.88;39212 B14784.110;44198 B14784.129;40980 B14784.147;45116 B14784.92;45158 B14784.112;45234 B14784.94;41576 B14784.148;45247 B14784.96;45234 B14784.114;45288 B14784.98"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12545 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1094599) 67108864, degreeTerms% "12545 1;12548 -1;22211 -1;25372 -1;28308 -1;32653 -2;23671 -1;32680 -1;38729 -1;32207 -1;35265 -1;38325 -2;39212 -2;43840 -1;43930 -1;43948 -2;44198 -2;28582 -1;35279 -1;33343 -1;39231 -1;40980 -1;41576 -1;45158 -1;45234 -2;45116 -1;45247 -1;45288 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12548 B14784.139;22211 B14784.130;23671 B14784.68;28308 B14784.100;32653 B14784.70;25372 B14784.146;32680 B14784.72;32653 B14784.102;38729 B14784.74;28582 B14784.117;33343 B14784.76;38325 B14784.104;39212 B14784.78;35279 B14784.119;39231 B14784.80;43948 B14784.106;44198 B14784.82;32207 B14784.125;43840 B14784.128;38325 B14784.108;43948 B14784.86;35265 B14784.127;43930 B14784.88;39212 B14784.110;44198 B14784.129;40980 B14784.147;45116 B14784.92;45158 B14784.112;45234 B14784.94;41576 B14784.148;45247 B14784.96;45234 B14784.114;45288 B14784.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12545 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-822425) 67108864, degreeTerms% "12545 1;12547 -1;22190 -1;28281 -1;25372 -1;32680 -2;23671 -1;32653 -1;38729 -1;32165 -1;38298 -2;35279 -1;39231 -2;43840 -1;43930 -2;43948 -1;44198 -2;28543 -1;35265 -1;33343 -1;39212 -1;40971 -1;45167 -1;41576 -1;45247 -2;45116 -1;45234 -1;45288 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12547 B14784.139;22190 B14784.67;23671 B14784.68;25372 B14784.69;32653 B14784.70;28281 B14784.71;32680 B14784.72;32680 B14784.73;38729 B14784.74;28543 B14784.75;33343 B14784.76;35265 B14784.77;39212 B14784.78;38298 B14784.79;39231 B14784.80;43930 B14784.81;44198 B14784.82;32165 B14784.83;43840 B14784.128;35279 B14784.85;43948 B14784.86;38298 B14784.87;43930 B14784.88;39231 B14784.89;44198 B14784.129;40971 B14784.145;45116 B14784.92;41576 B14784.93;45234 B14784.94;45167 B14784.95;45247 B14784.96;45247 B14784.97;45288 B14784.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12545 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-285469) 16777216, degreeTerms% "12545 1;12546 -1;25856 -1;28543 -1;28582 -1;33343 -1;32207 -1;35265 -1;38325 -1;39212 -1;32165 -1;38298 -1;35279 -1;39231 -1;43840 -1;43930 -1;43948 -1;44198 -1;37223 -1;40971 -2;40980 -2;45116 -2;41576 -2;45158 -1;45234 -2;45167 -1;45247 -2;45288 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12546 B14784.139;25856 B14784.116;28543 B14784.75;28582 B14784.117;33343 B14784.76;32207 B14784.103;35265 B14784.77;38325 B14784.104;39212 B14784.78;32165 B14784.118;38298 B14784.79;35279 B14784.119;39231 B14784.80;43840 B14784.105;43930 B14784.81;43948 B14784.106;44198 B14784.82;37223 B14784.120;40971 B14784.145;40980 B14784.147;45116 B14784.92;40980 B14784.111;41576 B14784.93;45158 B14784.112;45234 B14784.94;40971 B14784.122;45167 B14784.95;41576 B14784.148;45247 B14784.96;45116 B14784.149;45247 B14784.97;45234 B14784.114;45288 B14784.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12545 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-285469) 16777216, degreeTerms% "12545 1;12546 -1;25856 -1;32165 -1;32207 -1;43840 -1;28582 -1;35279 -1;38325 -1;43948 -1;28543 -1;38298 -1;35265 -1;43930 -1;33343 -1;39231 -1;39212 -1;44198 -1;37223 -1;40971 -2;40980 -2;45116 -2;41576 -2;45158 -1;45234 -2;45167 -1;45247 -2;45288 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12546 B14784.139;25856 B14784.116;28543 B14784.75;28582 B14784.117;33343 B14784.76;32207 B14784.103;35265 B14784.77;38325 B14784.104;39212 B14784.78;32165 B14784.118;38298 B14784.79;35279 B14784.119;39231 B14784.80;43840 B14784.105;43930 B14784.81;43948 B14784.106;44198 B14784.82;37223 B14784.120;40971 B14784.145;40980 B14784.147;45116 B14784.92;40980 B14784.111;41576 B14784.93;45158 B14784.112;45234 B14784.94;40971 B14784.122;45167 B14784.95;41576 B14784.148;45247 B14784.96;45116 B14784.149;45247 B14784.97;45234 B14784.114;45288 B14784.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12549 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-376891) 33554432, degreeTerms% "12549 1;12555 -1;22191 -1;23672 -1;25373 -1;32655 -1;28283 -1;32682 -1;32684 -1;38731 -1;28544 -1;33345 -1;35259 -1;39213 -1;38300 -1;39233 -1;43932 -1;44199 -1;32156 -1;43846 -1;35275 -1;43951 -1;38303 -1;43939 -1;39234 -1;44207 -1;40956 -1;45117 -1;41549 -1;45235 -1;45168 -1;45248 -1;45250 -1;45289 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12555 B14784.115;22191 B14784.67;23672 B14784.68;25373 B14784.69;32655 B14784.70;28283 B14784.71;32682 B14784.72;32684 B14784.73;38731 B14784.74;28544 B14784.75;33345 B14784.76;35259 B14784.77;39213 B14784.78;38300 B14784.79;39233 B14784.80;43932 B14784.81;44199 B14784.82;32156 B14784.83;43846 B14784.128;35275 B14784.85;43951 B14784.86;38303 B14784.87;43939 B14784.88;39234 B14784.89;44207 B14784.129;40956 B14784.145;45117 B14784.92;41549 B14784.93;45235 B14784.94;45168 B14784.95;45248 B14784.96;45250 B14784.97;45289 B14784.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12549 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1110233) 33554432, degreeTerms% "12549 1;12554 -1;22212 -1;23672 -1;28309 -1;32655 -1;25379 -1;32682 -1;32662 -1;38731 -1;28583 -1;33345 -1;38326 -1;39213 -1;35282 -1;39233 -1;43949 -1;44199 -1;32193 -1;43846 -1;38330 -1;43951 -1;35271 -1;43939 -1;39221 -1;44207 -1;40985 -1;45117 -1;45159 -1;45235 -1;41579 -1;45248 -1;45240 -1;45289 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12554 B14784.115;22212 B14784.130;23672 B14784.68;28309 B14784.100;32655 B14784.70;25379 B14784.146;32682 B14784.72;32662 B14784.102;38731 B14784.74;28583 B14784.117;33345 B14784.76;38326 B14784.104;39213 B14784.78;35282 B14784.119;39233 B14784.80;43949 B14784.106;44199 B14784.82;32193 B14784.125;43846 B14784.128;38330 B14784.108;43951 B14784.86;35271 B14784.127;43939 B14784.88;39221 B14784.110;44207 B14784.129;40985 B14784.147;45117 B14784.92;45159 B14784.112;45235 B14784.94;41579 B14784.148;45248 B14784.96;45240 B14784.114;45289 B14784.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14816
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14832

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12549 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-748287) 33554432, degreeTerms% "12549 1;12553 -1;22214 -1;25373 -1;28309 -1;32655 -1;23677 -1;32684 -1;32662 -1;38731 -1;32205 -1;35259 -1;38326 -1;39213 -1;43841 -1;43932 -1;43949 -1;44199 -1;28570 -1;35275 -1;38330 -1;43951 -1;33350 -1;39234 -1;39221 -1;44207 -1;40977 -1;41549 -1;45159 -1;45235 -1;45121 -1;45250 -1;45240 -1;45289 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12553 B14784.115;22214 B14784.99;25373 B14784.69;28309 B14784.100;32655 B14784.70;23677 B14784.132;32684 B14784.73;32662 B14784.102;38731 B14784.74;32205 B14784.103;35259 B14784.77;38326 B14784.104;39213 B14784.78;43841 B14784.105;43932 B14784.81;43949 B14784.106;44199 B14784.82;28570 B14784.107;35275 B14784.85;38330 B14784.108;43951 B14784.86;33350 B14784.133;39234 B14784.89;39221 B14784.110;44207 B14784.129;40977 B14784.111;41549 B14784.93;45159 B14784.112;45235 B14784.94;45121 B14784.149;45250 B14784.97;45240 B14784.114;45289 B14784.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12549 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1882379) 67108864, degreeTerms% "12549 1;12552 -1;22197 -1;28283 -1;25379 -1;32682 -1;23677 -1;32684 -1;32662 -1;38731 -1;32173 -1;38300 -1;35282 -1;39233 -1;43841 -1;43932 -1;43949 -1;44199 -1;28547 -1;38303 -1;35271 -1;43939 -1;33350 -1;39234 -1;39221 -1;44207 -1;40974 -1;45168 -1;41579 -1;45248 -1;45121 -1;45250 -1;45240 -1;45289 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12552 B14784.115;22197 B14784.135;28283 B14784.71;25379 B14784.146;32682 B14784.72;23677 B14784.132;32684 B14784.73;32662 B14784.102;38731 B14784.74;32173 B14784.118;38300 B14784.79;35282 B14784.119;39233 B14784.80;43841 B14784.105;43932 B14784.81;43949 B14784.106;44199 B14784.82;28547 B14784.126;38303 B14784.87;35271 B14784.127;43939 B14784.88;33350 B14784.133;39234 B14784.89;39221 B14784.110;44207 B14784.129;40974 B14784.142;45168 B14784.95;41579 B14784.148;45248 B14784.96;45121 B14784.149;45250 B14784.97;45240 B14784.114;45289 B14784.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12549 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1358699) 67108864, degreeTerms% "12549 1;12551 -1;25857 -1;28544 -1;28583 -1;33345 -1;32205 -1;35259 -1;38326 -1;39213 -1;32173 -1;38300 -1;35282 -1;39233 -1;43841 -1;43932 -1;43949 -1;44199 -1;37213 -1;40956 -1;40985 -1;45117 -1;40977 -1;41549 -1;45159 -1;45235 -1;40974 -1;45168 -1;41579 -1;45248 -1;45121 -1;45250 -1;45240 -1;45289 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12551 B14784.115;25857 B14784.116;28544 B14784.75;28583 B14784.117;33345 B14784.76;32205 B14784.103;35259 B14784.77;38326 B14784.104;39213 B14784.78;32173 B14784.118;38300 B14784.79;35282 B14784.119;39233 B14784.80;43841 B14784.105;43932 B14784.81;43949 B14784.106;44199 B14784.82;37213 B14784.138;40956 B14784.145;40985 B14784.147;45117 B14784.92;40977 B14784.111;41549 B14784.93;45159 B14784.112;45235 B14784.94;40974 B14784.142;45168 B14784.95;41579 B14784.148;45248 B14784.96;45121 B14784.149;45250 B14784.97;45240 B14784.114;45289 B14784.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12549 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-70877) 4194304, degreeTerms% "12549 1;12550 -1;25844 -1;32156 -1;32193 -1;43846 -1;28570 -1;35275 -1;38330 -1;43951 -1;28547 -1;38303 -1;35271 -1;43939 -1;33350 -1;39234 -1;39221 -1;44207 -1;37213 -1;40956 -1;40985 -1;45117 -1;40977 -1;41549 -1;45159 -1;45235 -1;40974 -1;45168 -1;41579 -1;45248 -1;45121 -1;45250 -1;45240 -1;45289 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12550 B14784.115;25844 B14784.124;32156 B14784.83;32193 B14784.125;43846 B14784.128;28570 B14784.107;35275 B14784.85;38330 B14784.108;43951 B14784.86;28547 B14784.126;38303 B14784.87;35271 B14784.127;43939 B14784.88;33350 B14784.133;39234 B14784.89;39221 B14784.110;44207 B14784.129;37213 B14784.138;40956 B14784.145;40985 B14784.147;45117 B14784.92;40977 B14784.111;41549 B14784.93;45159 B14784.112;45235 B14784.94;40974 B14784.142;45168 B14784.95;41579 B14784.148;45248 B14784.96;45121 B14784.149;45250 B14784.97;45240 B14784.114;45289 B14784.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12556 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1026789) 33554432, degreeTerms% "12556 1;12558 -1;22193 -1;23673 -1;25375 -1;32656 -3;28285 -1;38732 -1;28549 -1;33346 -1;35268 -2;39214 -3;38301 -2;43933 -3;44200 -2;32172 -1;43842 -1;40973 -1;45118 -1;41577 -1;45236 -3;45160 -1;45290 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12558 B14784.139;22193 B14784.67;23673 B14784.68;25375 B14784.69;32656 B14784.70;28285 B14784.71;32656 B14784.72;32656 B14784.73;38732 B14784.74;28549 B14784.75;33346 B14784.76;35268 B14784.77;39214 B14784.78;38301 B14784.79;39214 B14784.80;43933 B14784.81;44200 B14784.82;32172 B14784.83;43842 B14784.84;35268 B14784.85;43933 B14784.86;38301 B14784.87;43933 B14784.88;39214 B14784.89;44200 B14784.90;40973 B14784.145;45118 B14784.92;41577 B14784.93;45236 B14784.94;45160 B14784.95;45236 B14784.96;45236 B14784.97;45290 B14784.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12556 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1026789) 33554432, degreeTerms% "12556 1;12558 -1;22193 -1;23673 -1;28285 -1;32656 -3;25375 -1;38732 -1;28549 -1;33346 -1;38301 -2;39214 -3;35268 -2;43933 -3;44200 -2;32172 -1;43842 -1;40973 -1;45118 -1;45160 -1;45236 -3;41577 -1;45290 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12558 B14784.139;22193 B14784.67;23673 B14784.68;25375 B14784.69;32656 B14784.70;28285 B14784.71;32656 B14784.72;32656 B14784.73;38732 B14784.74;28549 B14784.75;33346 B14784.76;35268 B14784.77;39214 B14784.78;38301 B14784.79;39214 B14784.80;43933 B14784.81;44200 B14784.82;32172 B14784.83;43842 B14784.84;35268 B14784.85;43933 B14784.86;38301 B14784.87;43933 B14784.88;39214 B14784.89;44200 B14784.90;40973 B14784.145;45118 B14784.92;41577 B14784.93;45236 B14784.94;45160 B14784.95;45236 B14784.96;45236 B14784.97;45290 B14784.98"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12556 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1026789) 33554432, degreeTerms% "12556 1;12558 -1;22193 -1;25375 -1;28285 -1;32656 -3;23673 -1;38732 -1;32172 -1;35268 -2;38301 -2;39214 -3;43842 -1;43933 -3;44200 -2;28549 -1;33346 -1;40973 -1;41577 -1;45160 -1;45236 -3;45118 -1;45290 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12558 B14784.139;22193 B14784.67;23673 B14784.68;25375 B14784.69;32656 B14784.70;28285 B14784.71;32656 B14784.72;32656 B14784.73;38732 B14784.74;28549 B14784.75;33346 B14784.76;35268 B14784.77;39214 B14784.78;38301 B14784.79;39214 B14784.80;43933 B14784.81;44200 B14784.82;32172 B14784.83;43842 B14784.84;35268 B14784.85;43933 B14784.86;38301 B14784.87;43933 B14784.88;39214 B14784.89;44200 B14784.90;40973 B14784.145;45118 B14784.92;41577 B14784.93;45236 B14784.94;45160 B14784.95;45236 B14784.96;45236 B14784.97;45290 B14784.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12556 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1026789) 33554432, degreeTerms% "12556 1;12558 -1;22193 -1;28285 -1;25375 -1;32656 -3;23673 -1;38732 -1;32172 -1;38301 -2;35268 -2;39214 -3;43842 -1;43933 -3;44200 -2;28549 -1;33346 -1;40973 -1;45160 -1;41577 -1;45236 -3;45118 -1;45290 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12558 B14784.139;22193 B14784.67;23673 B14784.68;25375 B14784.69;32656 B14784.70;28285 B14784.71;32656 B14784.72;32656 B14784.73;38732 B14784.74;28549 B14784.75;33346 B14784.76;35268 B14784.77;39214 B14784.78;38301 B14784.79;39214 B14784.80;43933 B14784.81;44200 B14784.82;32172 B14784.83;43842 B14784.84;35268 B14784.85;43933 B14784.86;38301 B14784.87;43933 B14784.88;39214 B14784.89;44200 B14784.90;40973 B14784.145;45118 B14784.92;41577 B14784.93;45236 B14784.94;45160 B14784.95;45236 B14784.96;45236 B14784.97;45290 B14784.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12556 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-258531) 8388608, degreeTerms% "12556 1;12557 -1;25858 -1;28549 -2;33346 -1;32172 -2;35268 -2;38301 -2;39214 -2;43842 -1;43933 -2;44200 -1;37224 -1;40973 -4;45118 -2;41577 -2;45160 -2;45236 -4;45290 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12557 B14784.140;25858 B14784.116;28549 B14784.75;28549 B14784.117;33346 B14784.76;32172 B14784.103;35268 B14784.77;38301 B14784.104;39214 B14784.78;32172 B14784.118;38301 B14784.79;35268 B14784.119;39214 B14784.80;43842 B14784.105;43933 B14784.81;43933 B14784.106;44200 B14784.82;37224 B14784.120;40973 B14784.145;40973 B14784.147;45118 B14784.92;40973 B14784.111;41577 B14784.93;45160 B14784.112;45236 B14784.94;40973 B14784.122;45160 B14784.95;41577 B14784.123;45236 B14784.96;45118 B14784.143;45236 B14784.97;45236 B14784.114;45290 B14784.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12556 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-258531) 8388608, degreeTerms% "12556 1;12557 -1;25858 -1;32172 -2;43842 -1;28549 -2;35268 -2;38301 -2;43933 -2;33346 -1;39214 -2;44200 -1;37224 -1;40973 -4;45118 -2;41577 -2;45160 -2;45236 -4;45290 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12557 B14784.140;25858 B14784.116;28549 B14784.75;28549 B14784.117;33346 B14784.76;32172 B14784.103;35268 B14784.77;38301 B14784.104;39214 B14784.78;32172 B14784.118;38301 B14784.79;35268 B14784.119;39214 B14784.80;43842 B14784.105;43933 B14784.81;43933 B14784.106;44200 B14784.82;37224 B14784.120;40973 B14784.145;40973 B14784.147;45118 B14784.92;40973 B14784.111;41577 B14784.93;45160 B14784.112;45236 B14784.94;40973 B14784.122;45160 B14784.95;41577 B14784.123;45236 B14784.96;45118 B14784.143;45236 B14784.97;45236 B14784.114;45290 B14784.98"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12559 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (321487) 67108864, degreeTerms% "12559 1;12565 -1;22194 -1;23674 -1;25378 -1;32658 -1;28286 -1;32673 -1;32686 -1;38734 -1;28550 -1;33348 -1;35273 -1;39216 -1;38302 -1;39223 -1;43934 -1;44201 -1;32168 -1;43845 -1;35281 -1;43953 -1;38306 -1;43937 -1;39238 -1;44206 -1;40975 -1;45119 -1;41581 -1;45237 -1;45163 -1;45242 -1;45251 -1;45291 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12565 B14784.115;22194 B14784.67;23674 B14784.68;25378 B14784.69;32658 B14784.70;28286 B14784.71;32673 B14784.72;32686 B14784.73;38734 B14784.74;28550 B14784.75;33348 B14784.76;35273 B14784.77;39216 B14784.78;38302 B14784.79;39223 B14784.80;43934 B14784.81;44201 B14784.82;32168 B14784.83;43845 B14784.128;35281 B14784.85;43953 B14784.86;38306 B14784.87;43937 B14784.88;39238 B14784.89;44206 B14784.129;40975 B14784.91;45119 B14784.92;41581 B14784.93;45237 B14784.94;45163 B14784.95;45242 B14784.96;45251 B14784.97;45291 B14784.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12559 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (407643) 67108864, degreeTerms% "12559 1;12564 -1;22200 -1;23674 -1;28300 -1;32658 -1;25376 -1;32673 -1;32660 -1;38734 -1;28557 -1;33348 -1;38318 -1;39216 -1;35261 -1;39223 -1;43942 -1;44201 -1;32163 -1;43845 -1;38327 -1;43953 -1;35267 -1;43937 -1;39217 -1;44206 -1;40958 -1;45119 -1;45161 -1;45237 -1;41552 -1;45242 -1;45239 -1;45291 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12564 B14784.115;22200 B14784.130;23674 B14784.68;28300 B14784.100;32658 B14784.70;25376 B14784.146;32673 B14784.72;32660 B14784.102;38734 B14784.74;28557 B14784.117;33348 B14784.76;38318 B14784.104;39216 B14784.78;35261 B14784.119;39223 B14784.80;43942 B14784.106;44201 B14784.82;32163 B14784.125;43845 B14784.128;38327 B14784.108;43953 B14784.86;35267 B14784.127;43937 B14784.88;39217 B14784.110;44206 B14784.129;40958 B14784.147;45119 B14784.92;45161 B14784.112;45237 B14784.94;41552 B14784.123;45242 B14784.96;45239 B14784.114;45291 B14784.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12559 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1553933) 33554432, degreeTerms% "12559 1;12563 -1;22215 -1;25378 -1;28300 -1;32658 -1;23676 -1;32686 -1;32660 -1;38734 -1;32208 -1;35273 -1;38318 -1;39216 -1;43843 -1;43934 -1;43942 -1;44201 -1;28575 -1;35281 -1;38327 -1;43953 -1;33349 -1;39238 -1;39217 -1;44206 -1;40983 -1;41581 -1;45161 -1;45237 -1;45120 -1;45251 -1;45239 -1;45291 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12563 B14784.115;22215 B14784.99;25378 B14784.69;28300 B14784.100;32658 B14784.70;23676 B14784.132;32686 B14784.73;32660 B14784.102;38734 B14784.74;32208 B14784.103;35273 B14784.77;38318 B14784.104;39216 B14784.78;43843 B14784.105;43934 B14784.81;43942 B14784.106;44201 B14784.82;28575 B14784.107;35281 B14784.85;38327 B14784.108;43953 B14784.86;33349 B14784.133;39238 B14784.89;39217 B14784.110;44206 B14784.129;40983 B14784.111;41581 B14784.93;45161 B14784.112;45237 B14784.94;45120 B14784.149;45251 B14784.97;45239 B14784.114;45291 B14784.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12559 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2893457) 67108864, degreeTerms% "12559 1;12562 -1;22196 -1;28286 -1;25376 -1;32673 -1;23676 -1;32686 -1;32660 -1;38734 -1;32171 -1;38302 -1;35261 -1;39223 -1;43843 -1;43934 -1;43942 -1;44201 -1;28546 -1;38306 -1;35267 -1;43937 -1;33349 -1;39238 -1;39217 -1;44206 -1;40972 -1;45163 -1;41552 -1;45242 -1;45120 -1;45251 -1;45239 -1;45291 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12562 B14784.115;22196 B14784.135;28286 B14784.71;25376 B14784.146;32673 B14784.72;23676 B14784.132;32686 B14784.73;32660 B14784.102;38734 B14784.74;32171 B14784.118;38302 B14784.79;35261 B14784.119;39223 B14784.80;43843 B14784.105;43934 B14784.81;43942 B14784.106;44201 B14784.82;28546 B14784.126;38306 B14784.87;35267 B14784.127;43937 B14784.88;33349 B14784.133;39238 B14784.89;39217 B14784.110;44206 B14784.129;40972 B14784.122;45163 B14784.95;41552 B14784.123;45242 B14784.96;45120 B14784.149;45251 B14784.97;45239 B14784.114;45291 B14784.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12559 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2084483) 67108864, degreeTerms% "12559 1;12561 -1;25859 -1;28550 -1;28557 -1;33348 -1;32208 -1;35273 -1;38318 -1;39216 -1;32171 -1;38302 -1;35261 -1;39223 -1;43843 -1;43934 -1;43942 -1;44201 -1;37212 -1;40975 -1;40958 -1;45119 -1;40983 -1;41581 -1;45161 -1;45237 -1;40972 -1;45163 -1;41552 -1;45242 -1;45120 -1;45251 -1;45239 -1;45291 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12561 B14784.115;25859 B14784.116;28550 B14784.75;28557 B14784.117;33348 B14784.76;32208 B14784.103;35273 B14784.77;38318 B14784.104;39216 B14784.78;32171 B14784.118;38302 B14784.79;35261 B14784.119;39223 B14784.80;43843 B14784.105;43934 B14784.81;43942 B14784.106;44201 B14784.82;37212 B14784.150;40975 B14784.91;40958 B14784.147;45119 B14784.92;40983 B14784.111;41581 B14784.93;45161 B14784.112;45237 B14784.94;40972 B14784.122;45163 B14784.95;41552 B14784.123;45242 B14784.96;45120 B14784.149;45251 B14784.97;45239 B14784.114;45291 B14784.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12559 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-895161) 67108864, degreeTerms% "12559 1;12560 -1;25842 -1;32168 -1;32163 -1;43845 -1;28575 -1;35281 -1;38327 -1;43953 -1;28546 -1;38306 -1;35267 -1;43937 -1;33349 -1;39238 -1;39217 -1;44206 -1;37212 -1;40975 -1;40958 -1;45119 -1;40983 -1;41581 -1;45161 -1;45237 -1;40972 -1;45163 -1;41552 -1;45242 -1;45120 -1;45251 -1;45239 -1;45291 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12560 B14784.115;25842 B14784.136;32168 B14784.83;32163 B14784.125;43845 B14784.128;28575 B14784.107;35281 B14784.85;38327 B14784.108;43953 B14784.86;28546 B14784.126;38306 B14784.87;35267 B14784.127;43937 B14784.88;33349 B14784.133;39238 B14784.89;39217 B14784.110;44206 B14784.129;37212 B14784.150;40975 B14784.91;40958 B14784.147;45119 B14784.92;40983 B14784.111;41581 B14784.93;45161 B14784.112;45237 B14784.94;40972 B14784.122;45163 B14784.95;41552 B14784.123;45242 B14784.96;45120 B14784.149;45251 B14784.97;45239 B14784.114;45291 B14784.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14832
end
