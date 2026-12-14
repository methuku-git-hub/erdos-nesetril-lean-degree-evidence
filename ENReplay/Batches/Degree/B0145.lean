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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09216
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958
public import ENReplay.Keys.P015
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P033
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959
public import ENReplay.Keys.P034

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows09280

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07822 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1296843) 33554432, degreeTerms% "07822 1;07826 -1;17321 -1;17585 -1;20414 -1;20582 -1;20463 -1;20710 -1;23956 -1;24039 -1;25372 -2;25512 -2;29241 -2;29541 -2;30008 -2;30124 -2;34076 -2;34258 -2;35279 -1;35381 -1;36022 -1;36087 -1;36271 -1;36336 -1;36508 -1;36580 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07826 B09216.0;17321 B09216.58;17585 B09216.51;20414 B09216.65;20582 B09216.53;20463 B09216.3;20710 B09216.4;23956 B09216.66;24039 B09216.8;25372 B09216.67;25512 B09216.37;29241 B09216.40;29541 B09216.41;30008 B09216.75;30124 B09216.12;34076 B09216.15;34258 B09216.16;25372 B09216.68;25512 B09216.55;29241 B09216.61;29541 B09216.57;30008 B09216.74;30124 B09216.20;34076 B09216.23;34258 B09216.24;35279 B09216.44;35381 B09216.45;36022 B09216.48;36087 B09216.49;36271 B09216.27;36336 B09216.28;36508 B09216.31;36580 B09216.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07822 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-308189) 33554432, degreeTerms% "07822 1;07825 -1;18993 -1;19971 -1;20414 -1;20582 -1;23712 -1;23859 -1;23956 -1;24039 -1;27788 -2;28010 -2;29241 -2;29541 -2;33556 -2;33712 -2;34076 -2;34258 -2;35766 -1;35818 -1;36022 -1;36087 -1;36409 -1;36447 -1;36508 -1;36580 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07825 B09216.0;18993 B09216.62;19971 B09216.52;20414 B09216.65;20582 B09216.53;23712 B09216.5;23859 B09216.6;23956 B09216.66;24039 B09216.8;27788 B09216.69;28010 B09216.39;29241 B09216.40;29541 B09216.41;33556 B09216.13;33712 B09216.14;34076 B09216.15;34258 B09216.16;27788 B09216.70;28010 B09216.56;29241 B09216.61;29541 B09216.57;33556 B09216.21;33712 B09216.22;34076 B09216.23;34258 B09216.24;35766 B09216.71;35818 B09216.47;36022 B09216.48;36087 B09216.49;36409 B09216.29;36447 B09216.30;36508 B09216.31;36580 B09216.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07822 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-431363) 16777216, degreeTerms% "07822 1;07824 -1;20053 -1;20303 -1;20463 -1;20710 -1;23712 -1;23859 -1;23956 -1;24039 -1;29739 -2;29845 -2;30008 -2;30124 -2;33556 -2;33712 -2;34076 -2;34258 -2;36154 -1;36209 -1;36271 -1;36336 -1;36409 -1;36447 -1;36508 -1;36580 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07824 B09216.0;20053 B09216.1;20303 B09216.2;20463 B09216.3;20710 B09216.4;23712 B09216.5;23859 B09216.6;23956 B09216.66;24039 B09216.8;29739 B09216.9;29845 B09216.79;30008 B09216.75;30124 B09216.12;33556 B09216.13;33712 B09216.14;34076 B09216.15;34258 B09216.16;29739 B09216.17;29845 B09216.73;30008 B09216.74;30124 B09216.20;33556 B09216.21;33712 B09216.22;34076 B09216.23;34258 B09216.24;36154 B09216.25;36209 B09216.26;36271 B09216.27;36336 B09216.28;36409 B09216.29;36447 B09216.30;36508 B09216.31;36580 B09216.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07822 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (836219) 67108864, degreeTerms% "07822 1;07823 -1;24791 -1;25008 -1;25372 -1;25512 -1;27788 -1;28010 -1;29241 -1;29541 -1;29739 -1;29845 -1;30008 -1;30124 -1;33556 -1;33712 -1;34076 -1;34258 -1;33116 -1;35074 -1;35279 -1;35381 -1;35766 -1;35818 -1;36022 -1;36087 -1;36154 -1;36209 -1;36271 -1;36336 -1;36409 -1;36447 -1;36508 -1;36580 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07823 B09216.33;24791 B09216.34;25008 B09216.78;25372 B09216.67;25512 B09216.37;27788 B09216.69;28010 B09216.39;29241 B09216.40;29541 B09216.41;29739 B09216.9;29845 B09216.79;30008 B09216.75;30124 B09216.12;33556 B09216.13;33712 B09216.14;34076 B09216.15;34258 B09216.16;33116 B09216.42;35074 B09216.43;35279 B09216.44;35381 B09216.45;35766 B09216.71;35818 B09216.47;36022 B09216.48;36087 B09216.49;36154 B09216.25;36209 B09216.26;36271 B09216.27;36336 B09216.28;36409 B09216.29;36447 B09216.30;36508 B09216.31;36580 B09216.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (836219) 67108864, degreeTerms% "07822 1;07823 -1;24791 -1;25008 -1;25372 -1;25512 -1;27788 -1;28010 -1;29241 -1;29541 -1;29739 -1;29845 -1;30008 -1;30124 -1;33556 -1;33712 -1;34076 -1;34258 -1;33116 -1;35074 -1;35279 -1;35381 -1;35766 -1;35818 -1;36022 -1;36087 -1;36154 -1;36209 -1;36271 -1;36336 -1;36409 -1;36447 -1;36508 -1;36580 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07828 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1276235) 33554432, degreeTerms% "07828 1;07834 -1;17191 -1;17586 -1;19973 -1;20584 -1;20304 -1;20712 -1;23860 -1;24041 -1;25009 -1;25513 -1;28013 -1;29543 -1;29846 -1;30125 -1;33713 -1;34259 -1;25010 -1;25514 -1;28014 -1;29544 -1;29847 -1;30126 -1;33714 -1;34260 -1;35075 -1;35382 -1;35819 -1;36088 -1;36210 -1;36337 -1;36448 -1;36581 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07834 B09216.0;17191 B09216.50;17586 B09216.51;19973 B09216.52;20584 B09216.53;20304 B09216.2;20712 B09216.4;23860 B09216.6;24041 B09216.8;25009 B09216.78;25513 B09216.37;28013 B09216.39;29543 B09216.41;29846 B09216.10;30125 B09216.12;33713 B09216.14;34259 B09216.16;25010 B09216.72;25514 B09216.55;28014 B09216.56;29544 B09216.57;29847 B09216.73;30126 B09216.20;33714 B09216.22;34260 B09216.24;35075 B09216.43;35382 B09216.45;35819 B09216.47;36088 B09216.49;36210 B09216.26;36337 B09216.28;36448 B09216.30;36581 B09216.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07828 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (2298541) 67108864, degreeTerms% "07828 1;07833 -1;17322 -1;17586 -1;20416 -1;20584 -1;20465 -1;20712 -1;23958 -1;24041 -1;25363 -1;25513 -1;29243 -1;29543 -1;30000 -1;30125 -1;34077 -1;34259 -1;25374 -1;25514 -1;29244 -1;29544 -1;30009 -1;30126 -1;34078 -1;34260 -1;35280 -1;35382 -1;36023 -1;36088 -1;36272 -1;36337 -1;36509 -1;36581 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07833 B09216.0;17322 B09216.58;17586 B09216.51;20416 B09216.65;20584 B09216.53;20465 B09216.3;20712 B09216.4;23958 B09216.66;24041 B09216.8;25363 B09216.67;25513 B09216.37;29243 B09216.40;29543 B09216.41;30000 B09216.75;30125 B09216.12;34077 B09216.15;34259 B09216.16;25374 B09216.68;25514 B09216.55;29244 B09216.61;29544 B09216.57;30009 B09216.74;30126 B09216.20;34078 B09216.23;34260 B09216.24;35280 B09216.44;35382 B09216.45;36023 B09216.48;36088 B09216.49;36272 B09216.27;36337 B09216.28;36509 B09216.31;36581 B09216.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07828 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (597425) 16777216, degreeTerms% "07828 1;07832 -1;18998 -1;19973 -1;20416 -1;20584 -1;23713 -1;23860 -1;23958 -1;24041 -1;27794 -1;28013 -1;29243 -1;29543 -1;33557 -1;33713 -1;34077 -1;34259 -1;27796 -1;28014 -1;29244 -1;29544 -1;33558 -1;33714 -1;34078 -1;34260 -1;35769 -1;35819 -1;36023 -1;36088 -1;36410 -1;36448 -1;36509 -1;36581 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07832 B09216.0;18998 B09216.62;19973 B09216.52;20416 B09216.65;20584 B09216.53;23713 B09216.5;23860 B09216.6;23958 B09216.66;24041 B09216.8;27794 B09216.69;28013 B09216.39;29243 B09216.40;29543 B09216.41;33557 B09216.13;33713 B09216.14;34077 B09216.15;34259 B09216.16;27796 B09216.70;28014 B09216.56;29244 B09216.61;29544 B09216.57;33558 B09216.21;33714 B09216.22;34078 B09216.23;34260 B09216.24;35769 B09216.71;35819 B09216.47;36023 B09216.48;36088 B09216.49;36410 B09216.29;36448 B09216.30;36509 B09216.31;36581 B09216.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07828 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-429629) 16777216, degreeTerms% "07828 1;07831 -1;20054 -1;20304 -1;20465 -1;20712 -1;23713 -1;23860 -1;23958 -1;24041 -1;29734 -1;29846 -1;30000 -1;30125 -1;33557 -1;33713 -1;34077 -1;34259 -1;29740 -1;29847 -1;30009 -1;30126 -1;33558 -1;33714 -1;34078 -1;34260 -1;36155 -1;36210 -1;36272 -1;36337 -1;36410 -1;36448 -1;36509 -1;36581 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07831 B09216.0;20054 B09216.1;20304 B09216.2;20465 B09216.3;20712 B09216.4;23713 B09216.5;23860 B09216.6;23958 B09216.66;24041 B09216.8;29734 B09216.9;29846 B09216.10;30000 B09216.75;30125 B09216.12;33557 B09216.13;33713 B09216.14;34077 B09216.15;34259 B09216.16;29740 B09216.17;29847 B09216.73;30009 B09216.74;30126 B09216.20;33558 B09216.21;33714 B09216.22;34078 B09216.23;34260 B09216.24;36155 B09216.25;36210 B09216.26;36272 B09216.27;36337 B09216.28;36410 B09216.29;36448 B09216.30;36509 B09216.31;36581 B09216.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07828 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1724197) 67108864, degreeTerms% "07828 1;07830 -1;24787 -1;25009 -1;25363 -1;25513 -1;27794 -1;28013 -1;29243 -1;29543 -1;29734 -1;29846 -1;30000 -1;30125 -1;33557 -1;33713 -1;34077 -1;34259 -1;33101 -1;35075 -1;35280 -1;35382 -1;35769 -1;35819 -1;36023 -1;36088 -1;36155 -1;36210 -1;36272 -1;36337 -1;36410 -1;36448 -1;36509 -1;36581 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07830 B09216.0;24787 B09216.34;25009 B09216.78;25363 B09216.67;25513 B09216.37;27794 B09216.69;28013 B09216.39;29243 B09216.40;29543 B09216.41;29734 B09216.9;29846 B09216.10;30000 B09216.75;30125 B09216.12;33557 B09216.13;33713 B09216.14;34077 B09216.15;34259 B09216.16;33101 B09216.42;35075 B09216.43;35280 B09216.44;35382 B09216.45;35769 B09216.71;35819 B09216.47;36023 B09216.48;36088 B09216.49;36155 B09216.25;36210 B09216.26;36272 B09216.27;36337 B09216.28;36410 B09216.29;36448 B09216.30;36509 B09216.31;36581 B09216.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07828 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (66329) 4194304, degreeTerms% "07828 1;07829 -1;24792 -1;25010 -1;25374 -1;25514 -1;27796 -1;28014 -1;29244 -1;29544 -1;29740 -1;29847 -1;30009 -1;30126 -1;33558 -1;33714 -1;34078 -1;34260 -1;33101 -1;35075 -1;35280 -1;35382 -1;35769 -1;35819 -1;36023 -1;36088 -1;36155 -1;36210 -1;36272 -1;36337 -1;36410 -1;36448 -1;36509 -1;36581 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07829 B09216.0;24792 B09216.64;25010 B09216.72;25374 B09216.68;25514 B09216.55;27796 B09216.70;28014 B09216.56;29244 B09216.61;29544 B09216.57;29740 B09216.17;29847 B09216.73;30009 B09216.74;30126 B09216.20;33558 B09216.21;33714 B09216.22;34078 B09216.23;34260 B09216.24;33101 B09216.42;35075 B09216.43;35280 B09216.44;35382 B09216.45;35769 B09216.71;35819 B09216.47;36023 B09216.48;36088 B09216.49;36155 B09216.25;36210 B09216.26;36272 B09216.27;36337 B09216.28;36410 B09216.29;36448 B09216.30;36509 B09216.31;36581 B09216.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07835 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (78737) 33554432, degreeTerms% "07835 1;07840 -1;17192 -1;17587 -1;19972 -1;20586 -1;20305 -1;20713 -1;23861 -1;24043 -1;25011 -2;25515 -2;28012 -2;29546 -2;29850 -2;30129 -2;33718 -2;34264 -2;35077 -1;35384 -1;35820 -1;36089 -1;36211 -1;36338 -1;36449 -1;36582 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07840 B09216.0;17192 B09216.50;17587 B09216.51;19972 B09216.52;20586 B09216.53;20305 B09216.2;20713 B09216.4;23861 B09216.6;24043 B09216.8;25011 B09216.78;25515 B09216.37;28012 B09216.39;29546 B09216.41;29850 B09216.79;30129 B09216.12;33718 B09216.14;34264 B09216.16;25011 B09216.72;25515 B09216.55;28012 B09216.56;29546 B09216.57;29850 B09216.73;30129 B09216.20;33718 B09216.22;34264 B09216.24;35077 B09216.43;35384 B09216.45;35820 B09216.47;36089 B09216.49;36211 B09216.26;36338 B09216.28;36449 B09216.30;36582 B09216.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07835 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1903773) 67108864, degreeTerms% "07835 1;07839 -1;17327 -1;17587 -1;20420 -1;20586 -1;20469 -1;20713 -1;23962 -1;24043 -1;25379 -2;25515 -2;29246 -2;29546 -2;30013 -2;30129 -2;34082 -2;34264 -2;35282 -1;35384 -1;36026 -1;36089 -1;36275 -1;36338 -1;36510 -1;36582 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07839 B09216.0;17327 B09216.58;17587 B09216.51;20420 B09216.65;20586 B09216.53;20469 B09216.3;20713 B09216.4;23962 B09216.66;24043 B09216.8;25379 B09216.67;25515 B09216.37;29246 B09216.40;29546 B09216.41;30013 B09216.75;30129 B09216.12;34082 B09216.15;34264 B09216.16;25379 B09216.68;25515 B09216.55;29246 B09216.61;29546 B09216.57;30013 B09216.74;30129 B09216.20;34082 B09216.23;34264 B09216.24;35282 B09216.44;35384 B09216.45;36026 B09216.48;36089 B09216.49;36275 B09216.27;36338 B09216.28;36510 B09216.31;36582 B09216.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07835 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1020061) 67108864, degreeTerms% "07835 1;07838 -1;18994 -1;19972 -1;20420 -1;20586 -1;23714 -1;23861 -1;23962 -1;24043 -1;27790 -2;28012 -2;29246 -2;29546 -2;33562 -2;33718 -2;34082 -2;34264 -2;35762 -1;35820 -1;36026 -1;36089 -1;36411 -1;36449 -1;36510 -1;36582 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07838 B09216.0;18994 B09216.62;19972 B09216.52;20420 B09216.65;20586 B09216.53;23714 B09216.5;23861 B09216.6;23962 B09216.66;24043 B09216.8;27790 B09216.69;28012 B09216.39;29246 B09216.40;29546 B09216.41;33562 B09216.13;33718 B09216.14;34082 B09216.15;34264 B09216.16;27790 B09216.70;28012 B09216.56;29246 B09216.61;29546 B09216.57;33562 B09216.21;33718 B09216.22;34082 B09216.23;34264 B09216.24;35762 B09216.71;35820 B09216.47;36026 B09216.48;36089 B09216.49;36411 B09216.29;36449 B09216.30;36510 B09216.31;36582 B09216.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07835 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-405705) 33554432, degreeTerms% "07835 1;07837 -1;20055 -1;20305 -1;20469 -1;20713 -1;23714 -1;23861 -1;23962 -1;24043 -1;29742 -2;29850 -2;30013 -2;30129 -2;33562 -2;33718 -2;34082 -2;34264 -2;36158 -1;36211 -1;36275 -1;36338 -1;36411 -1;36449 -1;36510 -1;36582 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07837 B09216.0;20055 B09216.1;20305 B09216.2;20469 B09216.3;20713 B09216.4;23714 B09216.5;23861 B09216.6;23962 B09216.66;24043 B09216.8;29742 B09216.9;29850 B09216.79;30013 B09216.75;30129 B09216.12;33562 B09216.13;33718 B09216.14;34082 B09216.15;34264 B09216.16;29742 B09216.17;29850 B09216.73;30013 B09216.74;30129 B09216.20;33562 B09216.21;33718 B09216.22;34082 B09216.23;34264 B09216.24;36158 B09216.25;36211 B09216.26;36275 B09216.27;36338 B09216.28;36411 B09216.29;36449 B09216.30;36510 B09216.31;36582 B09216.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07835 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-120585) 16777216, degreeTerms% "07835 1;07836 -1;24794 -1;25011 -1;25379 -1;25515 -1;27790 -1;28012 -1;29246 -1;29546 -1;29742 -1;29850 -1;30013 -1;30129 -1;33562 -1;33718 -1;34082 -1;34264 -1;33114 -1;35077 -1;35282 -1;35384 -1;35762 -1;35820 -1;36026 -1;36089 -1;36158 -1;36211 -1;36275 -1;36338 -1;36411 -1;36449 -1;36510 -1;36582 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07836 B09216.33;24794 B09216.34;25011 B09216.78;25379 B09216.67;25515 B09216.37;27790 B09216.69;28012 B09216.39;29246 B09216.40;29546 B09216.41;29742 B09216.9;29850 B09216.79;30013 B09216.75;30129 B09216.12;33562 B09216.13;33718 B09216.14;34082 B09216.15;34264 B09216.16;33114 B09216.42;35077 B09216.43;35282 B09216.44;35384 B09216.45;35762 B09216.71;35820 B09216.47;36026 B09216.48;36089 B09216.49;36158 B09216.25;36211 B09216.26;36275 B09216.27;36338 B09216.28;36411 B09216.29;36449 B09216.30;36510 B09216.31;36582 B09216.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows09280
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09296

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07835 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-120585) 16777216, degreeTerms% "07835 1;07836 -1;24794 -1;25011 -1;25379 -1;25515 -1;27790 -1;28012 -1;29246 -1;29546 -1;29742 -1;29850 -1;30013 -1;30129 -1;33562 -1;33718 -1;34082 -1;34264 -1;33114 -1;35077 -1;35282 -1;35384 -1;35762 -1;35820 -1;36026 -1;36089 -1;36158 -1;36211 -1;36275 -1;36338 -1;36411 -1;36449 -1;36510 -1;36582 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07836 B09216.33;24794 B09216.34;25011 B09216.78;25379 B09216.67;25515 B09216.37;27790 B09216.69;28012 B09216.39;29246 B09216.40;29546 B09216.41;29742 B09216.9;29850 B09216.79;30013 B09216.75;30129 B09216.12;33562 B09216.13;33718 B09216.14;34082 B09216.15;34264 B09216.16;33114 B09216.42;35077 B09216.43;35282 B09216.44;35384 B09216.45;35762 B09216.71;35820 B09216.47;36026 B09216.48;36089 B09216.49;36158 B09216.25;36211 B09216.26;36275 B09216.27;36338 B09216.28;36411 B09216.29;36449 B09216.30;36510 B09216.31;36582 B09216.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07841 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (576829) 16777216, degreeTerms% "07841 1;07847 -1;17193 -1;17588 -1;19977 -1;20591 -1;20307 -1;20715 -1;23863 -1;24045 -1;25008 -1;25517 -1;28025 -1;29554 -1;29845 -1;30130 -1;33719 -1;34265 -1;25013 -1;25522 -1;28028 -1;29559 -1;29851 -1;30135 -1;33725 -1;34271 -1;35078 -1;35385 -1;35821 -1;36090 -1;36212 -1;36339 -1;36450 -1;36583 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07847 B09216.0;17193 B09216.50;17588 B09216.51;19977 B09216.52;20591 B09216.53;20307 B09216.2;20715 B09216.4;23863 B09216.6;24045 B09216.8;25008 B09216.35;25517 B09216.37;28025 B09216.39;29554 B09216.41;29845 B09216.10;30130 B09216.12;33719 B09216.14;34265 B09216.16;25013 B09216.72;25522 B09216.55;28028 B09216.56;29559 B09216.57;29851 B09216.18;30135 B09216.20;33725 B09216.22;34271 B09216.24;35078 B09216.43;35385 B09216.45;35821 B09216.47;36090 B09216.49;36212 B09216.26;36339 B09216.28;36450 B09216.30;36583 B09216.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07841 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (1451) 33554432, degreeTerms% "07841 1;07846 -1;17328 -1;17588 -1;20428 -1;20591 -1;20478 -1;20715 -1;23972 -1;24045 -1;25362 -1;25517 -1;29254 -1;29554 -1;29999 -1;30130 -1;34083 -1;34265 -1;25386 -1;25522 -1;29259 -1;29559 -1;30015 -1;30135 -1;34089 -1;34271 -1;35283 -1;35385 -1;36027 -1;36090 -1;36276 -1;36339 -1;36511 -1;36583 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07846 B09216.0;17328 B09216.58;17588 B09216.51;20428 B09216.65;20591 B09216.53;20478 B09216.3;20715 B09216.4;23972 B09216.66;24045 B09216.8;25362 B09216.67;25517 B09216.37;29254 B09216.40;29554 B09216.41;29999 B09216.75;30130 B09216.12;34083 B09216.15;34265 B09216.16;25386 B09216.68;25522 B09216.55;29259 B09216.61;29559 B09216.57;30015 B09216.74;30135 B09216.20;34089 B09216.23;34271 B09216.24;35283 B09216.44;35385 B09216.45;36027 B09216.48;36090 B09216.49;36276 B09216.27;36339 B09216.28;36511 B09216.31;36583 B09216.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07841 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (2047567) 67108864, degreeTerms% "07841 1;07845 -1;19015 -1;19977 -1;20428 -1;20591 -1;23717 -1;23863 -1;23972 -1;24045 -1;27809 -1;28025 -1;29254 -1;29554 -1;33563 -1;33719 -1;34083 -1;34265 -1;27811 -1;28028 -1;29259 -1;29559 -1;33569 -1;33725 -1;34089 -1;34271 -1;35771 -1;35821 -1;36027 -1;36090 -1;36412 -1;36450 -1;36511 -1;36583 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07845 B09216.0;19015 B09216.62;19977 B09216.52;20428 B09216.65;20591 B09216.53;23717 B09216.5;23863 B09216.6;23972 B09216.66;24045 B09216.8;27809 B09216.38;28025 B09216.39;29254 B09216.40;29554 B09216.41;33563 B09216.13;33719 B09216.14;34083 B09216.15;34265 B09216.16;27811 B09216.63;28028 B09216.56;29259 B09216.61;29559 B09216.57;33569 B09216.21;33725 B09216.22;34089 B09216.23;34271 B09216.24;35771 B09216.71;35821 B09216.47;36027 B09216.48;36090 B09216.49;36412 B09216.29;36450 B09216.30;36511 B09216.31;36583 B09216.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07841 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-126525) 8388608, degreeTerms% "07841 1;07844 -1;20057 -1;20307 -1;20478 -1;20715 -1;23717 -1;23863 -1;23972 -1;24045 -1;29733 -1;29845 -1;29999 -1;30130 -1;33563 -1;33719 -1;34083 -1;34265 -1;29744 -1;29851 -1;30015 -1;30135 -1;33569 -1;33725 -1;34089 -1;34271 -1;36159 -1;36212 -1;36276 -1;36339 -1;36412 -1;36450 -1;36511 -1;36583 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07844 B09216.0;20057 B09216.1;20307 B09216.2;20478 B09216.3;20715 B09216.4;23717 B09216.5;23863 B09216.6;23972 B09216.66;24045 B09216.8;29733 B09216.9;29845 B09216.10;29999 B09216.75;30130 B09216.12;33563 B09216.13;33719 B09216.14;34083 B09216.15;34265 B09216.16;29744 B09216.17;29851 B09216.18;30015 B09216.74;30135 B09216.20;33569 B09216.21;33725 B09216.22;34089 B09216.23;34271 B09216.24;36159 B09216.25;36212 B09216.26;36276 B09216.27;36339 B09216.28;36412 B09216.29;36450 B09216.30;36511 B09216.31;36583 B09216.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07841 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (2263813) 33554432, degreeTerms% "07841 1;07843 -1;24786 -1;25008 -1;25362 -1;25517 -1;27809 -1;28025 -1;29254 -1;29554 -1;29733 -1;29845 -1;29999 -1;30130 -1;33563 -1;33719 -1;34083 -1;34265 -1;33095 -1;35078 -1;35283 -1;35385 -1;35771 -1;35821 -1;36027 -1;36090 -1;36159 -1;36212 -1;36276 -1;36339 -1;36412 -1;36450 -1;36511 -1;36583 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07843 B09216.0;24786 B09216.34;25008 B09216.35;25362 B09216.67;25517 B09216.37;27809 B09216.38;28025 B09216.39;29254 B09216.40;29554 B09216.41;29733 B09216.9;29845 B09216.10;29999 B09216.75;30130 B09216.12;33563 B09216.13;33719 B09216.14;34083 B09216.15;34265 B09216.16;33095 B09216.42;35078 B09216.43;35283 B09216.44;35385 B09216.45;35771 B09216.71;35821 B09216.47;36027 B09216.48;36090 B09216.49;36159 B09216.25;36212 B09216.26;36276 B09216.27;36339 B09216.28;36412 B09216.29;36450 B09216.30;36511 B09216.31;36583 B09216.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07841 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-254969) 16777216, degreeTerms% "07841 1;07842 -1;24795 -1;25013 -1;25386 -1;25522 -1;27811 -1;28028 -1;29259 -1;29559 -1;29744 -1;29851 -1;30015 -1;30135 -1;33569 -1;33725 -1;34089 -1;34271 -1;33095 -1;35078 -1;35283 -1;35385 -1;35771 -1;35821 -1;36027 -1;36090 -1;36159 -1;36212 -1;36276 -1;36339 -1;36412 -1;36450 -1;36511 -1;36583 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07842 B09216.0;24795 B09216.64;25013 B09216.72;25386 B09216.68;25522 B09216.55;27811 B09216.63;28028 B09216.56;29259 B09216.61;29559 B09216.57;29744 B09216.17;29851 B09216.18;30015 B09216.74;30135 B09216.20;33569 B09216.21;33725 B09216.22;34089 B09216.23;34271 B09216.24;33095 B09216.42;35078 B09216.43;35283 B09216.44;35385 B09216.45;35771 B09216.71;35821 B09216.47;36027 B09216.48;36090 B09216.49;36159 B09216.25;36212 B09216.26;36276 B09216.27;36339 B09216.28;36412 B09216.29;36450 B09216.30;36511 B09216.31;36583 B09216.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07848 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-5228715) 67108864, degreeTerms% "07848 1;07853 -1;17194 -1;17589 -1;19978 -1;20592 -1;20308 -1;20716 -1;23864 -1;24046 -1;25010 -2;25519 -2;28026 -2;29555 -2;29847 -2;30131 -2;33720 -2;34266 -2;35079 -1;35386 -1;35822 -1;36091 -1;36213 -1;36340 -1;36451 -1;36584 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07853 B09216.0;17194 B09216.50;17589 B09216.51;19978 B09216.52;20592 B09216.53;20308 B09216.2;20716 B09216.4;23864 B09216.6;24046 B09216.8;25010 B09216.35;25519 B09216.37;28026 B09216.39;29555 B09216.41;29847 B09216.10;30131 B09216.12;33720 B09216.14;34266 B09216.16;25010 B09216.54;25519 B09216.55;28026 B09216.56;29555 B09216.57;29847 B09216.18;30131 B09216.20;33720 B09216.22;34266 B09216.24;35079 B09216.43;35386 B09216.45;35822 B09216.47;36091 B09216.49;36213 B09216.26;36340 B09216.28;36451 B09216.30;36584 B09216.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07848 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-350271) 8388608, degreeTerms% "07848 1;07852 -1;17329 -1;17589 -1;20429 -1;20592 -1;20479 -1;20716 -1;23973 -1;24046 -1;25365 -2;25519 -2;29255 -2;29555 -2;30001 -2;30131 -2;34084 -2;34266 -2;35284 -1;35386 -1;36028 -1;36091 -1;36277 -1;36340 -1;36512 -1;36584 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07852 B09216.0;17329 B09216.58;17589 B09216.51;20429 B09216.65;20592 B09216.53;20479 B09216.3;20716 B09216.4;23973 B09216.66;24046 B09216.8;25365 B09216.67;25519 B09216.37;29255 B09216.40;29555 B09216.41;30001 B09216.75;30131 B09216.12;34084 B09216.15;34266 B09216.16;25365 B09216.68;25519 B09216.55;29255 B09216.61;29555 B09216.57;30001 B09216.74;30131 B09216.20;34084 B09216.23;34266 B09216.24;35284 B09216.44;35386 B09216.45;36028 B09216.48;36091 B09216.49;36277 B09216.27;36340 B09216.28;36512 B09216.31;36584 B09216.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07848 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1062237) 33554432, degreeTerms% "07848 1;07851 -1;19016 -1;19978 -1;20429 -1;20592 -1;23718 -1;23864 -1;23973 -1;24046 -1;27810 -2;28026 -2;29255 -2;29555 -2;33564 -2;33720 -2;34084 -2;34266 -2;35772 -1;35822 -1;36028 -1;36091 -1;36413 -1;36451 -1;36512 -1;36584 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07851 B09216.0;19016 B09216.62;19978 B09216.52;20429 B09216.65;20592 B09216.53;23718 B09216.5;23864 B09216.6;23973 B09216.66;24046 B09216.8;27810 B09216.38;28026 B09216.39;29255 B09216.40;29555 B09216.41;33564 B09216.13;33720 B09216.14;34084 B09216.15;34266 B09216.16;27810 B09216.63;28026 B09216.56;29255 B09216.61;29555 B09216.57;33564 B09216.21;33720 B09216.22;34084 B09216.23;34266 B09216.24;35772 B09216.46;35822 B09216.47;36028 B09216.48;36091 B09216.49;36413 B09216.29;36451 B09216.30;36512 B09216.31;36584 B09216.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07848 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (738981) 16777216, degreeTerms% "07848 1;07850 -1;20058 -1;20308 -1;20479 -1;20716 -1;23718 -1;23864 -1;23973 -1;24046 -1;29735 -2;29847 -2;30001 -2;30131 -2;33564 -2;33720 -2;34084 -2;34266 -2;36160 -1;36213 -1;36277 -1;36340 -1;36413 -1;36451 -1;36512 -1;36584 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07850 B09216.0;20058 B09216.1;20308 B09216.2;20479 B09216.3;20716 B09216.4;23718 B09216.5;23864 B09216.6;23973 B09216.66;24046 B09216.8;29735 B09216.9;29847 B09216.10;30001 B09216.75;30131 B09216.12;33564 B09216.13;33720 B09216.14;34084 B09216.15;34266 B09216.16;29735 B09216.17;29847 B09216.18;30001 B09216.74;30131 B09216.20;33564 B09216.21;33720 B09216.22;34084 B09216.23;34266 B09216.24;36160 B09216.25;36213 B09216.26;36277 B09216.27;36340 B09216.28;36413 B09216.29;36451 B09216.30;36512 B09216.31;36584 B09216.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07848 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2760221) 33554432, degreeTerms% "07848 1;07849 -1;24788 -1;25010 -1;25365 -1;25519 -1;27810 -1;28026 -1;29255 -1;29555 -1;29735 -1;29847 -1;30001 -1;30131 -1;33564 -1;33720 -1;34084 -1;34266 -1;33097 -1;35079 -1;35284 -1;35386 -1;35772 -1;35822 -1;36028 -1;36091 -1;36160 -1;36213 -1;36277 -1;36340 -1;36413 -1;36451 -1;36512 -1;36584 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07849 B09216.33;24788 B09216.34;25010 B09216.35;25365 B09216.67;25519 B09216.37;27810 B09216.38;28026 B09216.39;29255 B09216.40;29555 B09216.41;29735 B09216.9;29847 B09216.10;30001 B09216.75;30131 B09216.12;33564 B09216.13;33720 B09216.14;34084 B09216.15;34266 B09216.16;33097 B09216.42;35079 B09216.43;35284 B09216.44;35386 B09216.45;35772 B09216.46;35822 B09216.47;36028 B09216.48;36091 B09216.49;36160 B09216.25;36213 B09216.26;36277 B09216.27;36340 B09216.28;36413 B09216.29;36451 B09216.30;36512 B09216.31;36584 B09216.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-2760221) 33554432, degreeTerms% "07848 1;07849 -1;24788 -1;25010 -1;25365 -1;25519 -1;27810 -1;28026 -1;29255 -1;29555 -1;29735 -1;29847 -1;30001 -1;30131 -1;33564 -1;33720 -1;34084 -1;34266 -1;33097 -1;35079 -1;35284 -1;35386 -1;35772 -1;35822 -1;36028 -1;36091 -1;36160 -1;36213 -1;36277 -1;36340 -1;36413 -1;36451 -1;36512 -1;36584 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07854 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2613031) 67108864, degreeTerms% "07854 1;07860 -1;17195 -1;17590 -1;19976 -1;20594 -1;20309 -1;20717 -1;23865 -1;24048 -1;25012 -1;25520 -1;28022 -1;29557 -1;29849 -1;30134 -1;33724 -1;34270 -1;25014 -1;25523 -1;28023 -1;29561 -1;29853 -1;30138 -1;33729 -1;34275 -1;35082 -1;35389 -1;35823 -1;36092 -1;36214 -1;36341 -1;36452 -1;36585 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07860 B09216.0;17195 B09216.50;17590 B09216.51;19976 B09216.52;20594 B09216.53;20309 B09216.2;20717 B09216.4;23865 B09216.6;24048 B09216.8;25012 B09216.35;25520 B09216.37;28022 B09216.39;29557 B09216.41;29849 B09216.10;30134 B09216.12;33724 B09216.14;34270 B09216.16;25014 B09216.72;25523 B09216.55;28023 B09216.56;29561 B09216.57;29853 B09216.18;30138 B09216.20;33729 B09216.22;34275 B09216.24;35082 B09216.43;35389 B09216.45;35823 B09216.47;36092 B09216.49;36214 B09216.26;36341 B09216.28;36452 B09216.30;36585 B09216.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07854 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-136251) 33554432, degreeTerms% "07854 1;07859 -1;17335 -1;17590 -1;20432 -1;20594 -1;20484 -1;20717 -1;23976 -1;24048 -1;25371 -1;25520 -1;29257 -1;29557 -1;30006 -1;30134 -1;34088 -1;34270 -1;25389 -1;25523 -1;29261 -1;29561 -1;30018 -1;30138 -1;34093 -1;34275 -1;35287 -1;35389 -1;36031 -1;36092 -1;36280 -1;36341 -1;36513 -1;36585 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07859 B09216.0;17335 B09216.58;17590 B09216.51;20432 B09216.65;20594 B09216.53;20484 B09216.3;20717 B09216.4;23976 B09216.66;24048 B09216.8;25371 B09216.67;25520 B09216.37;29257 B09216.40;29557 B09216.41;30006 B09216.75;30134 B09216.12;34088 B09216.15;34270 B09216.16;25389 B09216.68;25523 B09216.55;29261 B09216.61;29561 B09216.57;30018 B09216.74;30138 B09216.20;34093 B09216.23;34275 B09216.24;35287 B09216.44;35389 B09216.45;36031 B09216.48;36092 B09216.49;36280 B09216.27;36341 B09216.28;36513 B09216.31;36585 B09216.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07854 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-175207) 8388608, degreeTerms% "07854 1;07858 -1;19003 -1;19976 -1;20432 -1;20594 -1;23719 -1;23865 -1;23976 -1;24048 -1;27806 -1;28022 -1;29257 -1;29557 -1;33568 -1;33724 -1;34088 -1;34270 -1;27808 -1;28023 -1;29261 -1;29561 -1;33573 -1;33729 -1;34093 -1;34275 -1;35764 -1;35823 -1;36031 -1;36092 -1;36414 -1;36452 -1;36513 -1;36585 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07858 B09216.0;19003 B09216.62;19976 B09216.52;20432 B09216.65;20594 B09216.53;23719 B09216.5;23865 B09216.6;23976 B09216.66;24048 B09216.8;27806 B09216.69;28022 B09216.39;29257 B09216.40;29557 B09216.41;33568 B09216.13;33724 B09216.14;34088 B09216.15;34270 B09216.16;27808 B09216.70;28023 B09216.56;29261 B09216.61;29561 B09216.57;33573 B09216.21;33729 B09216.22;34093 B09216.23;34275 B09216.24;35764 B09216.71;35823 B09216.47;36031 B09216.48;36092 B09216.49;36414 B09216.29;36452 B09216.30;36513 B09216.31;36585 B09216.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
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

end EN.Certificate.ReplayDegreeRows.Rows09296
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09312

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07854 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (108281) 8388608, degreeTerms% "07854 1;07857 -1;20059 -1;20309 -1;20484 -1;20717 -1;23719 -1;23865 -1;23976 -1;24048 -1;29737 -1;29849 -1;30006 -1;30134 -1;33568 -1;33724 -1;34088 -1;34270 -1;29746 -1;29853 -1;30018 -1;30138 -1;33573 -1;33729 -1;34093 -1;34275 -1;36163 -1;36214 -1;36280 -1;36341 -1;36414 -1;36452 -1;36513 -1;36585 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07857 B09216.0;20059 B09216.1;20309 B09216.2;20484 B09216.3;20717 B09216.4;23719 B09216.5;23865 B09216.6;23976 B09216.66;24048 B09216.8;29737 B09216.9;29849 B09216.10;30006 B09216.75;30134 B09216.12;33568 B09216.13;33724 B09216.14;34088 B09216.15;34270 B09216.16;29746 B09216.17;29853 B09216.18;30018 B09216.74;30138 B09216.20;33573 B09216.21;33729 B09216.22;34093 B09216.23;34275 B09216.24;36163 B09216.25;36214 B09216.26;36280 B09216.27;36341 B09216.28;36414 B09216.29;36452 B09216.30;36513 B09216.31;36585 B09216.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07854 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (3476531) 67108864, degreeTerms% "07854 1;07856 -1;24790 -1;25012 -1;25371 -1;25520 -1;27806 -1;28022 -1;29257 -1;29557 -1;29737 -1;29849 -1;30006 -1;30134 -1;33568 -1;33724 -1;34088 -1;34270 -1;33100 -1;35082 -1;35287 -1;35389 -1;35764 -1;35823 -1;36031 -1;36092 -1;36163 -1;36214 -1;36280 -1;36341 -1;36414 -1;36452 -1;36513 -1;36585 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07856 B09216.0;24790 B09216.34;25012 B09216.35;25371 B09216.67;25520 B09216.37;27806 B09216.69;28022 B09216.39;29257 B09216.40;29557 B09216.41;29737 B09216.9;29849 B09216.10;30006 B09216.75;30134 B09216.12;33568 B09216.13;33724 B09216.14;34088 B09216.15;34270 B09216.16;33100 B09216.42;35082 B09216.43;35287 B09216.44;35389 B09216.45;35764 B09216.71;35823 B09216.47;36031 B09216.48;36092 B09216.49;36163 B09216.25;36214 B09216.26;36280 B09216.27;36341 B09216.28;36414 B09216.29;36452 B09216.30;36513 B09216.31;36585 B09216.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07854 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (306473) 33554432, degreeTerms% "07854 1;07855 -1;24797 -1;25014 -1;25389 -1;25523 -1;27808 -1;28023 -1;29261 -1;29561 -1;29746 -1;29853 -1;30018 -1;30138 -1;33573 -1;33729 -1;34093 -1;34275 -1;33100 -1;35082 -1;35287 -1;35389 -1;35764 -1;35823 -1;36031 -1;36092 -1;36163 -1;36214 -1;36280 -1;36341 -1;36414 -1;36452 -1;36513 -1;36585 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07855 B09216.0;24797 B09216.64;25014 B09216.72;25389 B09216.68;25523 B09216.55;27808 B09216.70;28023 B09216.56;29261 B09216.61;29561 B09216.57;29746 B09216.17;29853 B09216.18;30018 B09216.74;30138 B09216.20;33573 B09216.21;33729 B09216.22;34093 B09216.23;34275 B09216.24;33100 B09216.42;35082 B09216.43;35287 B09216.44;35389 B09216.45;35764 B09216.71;35823 B09216.47;36031 B09216.48;36092 B09216.49;36163 B09216.25;36214 B09216.26;36280 B09216.27;36341 B09216.28;36414 B09216.29;36452 B09216.30;36513 B09216.31;36585 B09216.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07861 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (204057) 67108864, degreeTerms% "07861 1;07866 -1;17196 -1;17591 -1;19974 -1;20597 -1;20311 -1;20718 -1;23867 -1;24051 -1;25015 -2;25525 -2;28021 -2;29566 -2;29856 -2;30144 -2;33739 -2;34285 -2;35086 -1;35393 -1;35824 -1;36093 -1;36215 -1;36342 -1;36453 -1;36586 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07866 B09216.0;17196 B09216.50;17591 B09216.51;19974 B09216.52;20597 B09216.53;20311 B09216.2;20718 B09216.4;23867 B09216.6;24051 B09216.8;25015 B09216.78;25525 B09216.37;28021 B09216.39;29566 B09216.41;29856 B09216.10;30144 B09216.12;33739 B09216.14;34285 B09216.16;25015 B09216.72;25525 B09216.55;28021 B09216.56;29566 B09216.57;29856 B09216.18;30144 B09216.20;33739 B09216.22;34285 B09216.24;35086 B09216.43;35393 B09216.45;35824 B09216.47;36093 B09216.49;36215 B09216.26;36342 B09216.28;36453 B09216.30;36586 B09216.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07861 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1423395) 67108864, degreeTerms% "07861 1;07865 -1;17351 -1;17591 -1;20434 -1;20597 -1;20499 -1;20718 -1;23979 -1;24051 -1;25390 -2;25525 -2;29266 -2;29566 -2;30022 -2;30144 -2;34103 -2;34285 -2;35291 -1;35393 -1;36032 -1;36093 -1;36281 -1;36342 -1;36514 -1;36586 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07865 B09216.0;17351 B09216.58;17591 B09216.51;20434 B09216.65;20597 B09216.53;20499 B09216.3;20718 B09216.4;23979 B09216.66;24051 B09216.8;25390 B09216.36;25525 B09216.37;29266 B09216.40;29566 B09216.41;30022 B09216.75;30144 B09216.12;34103 B09216.15;34285 B09216.16;25390 B09216.60;25525 B09216.55;29266 B09216.61;29566 B09216.57;30022 B09216.74;30144 B09216.20;34103 B09216.23;34285 B09216.24;35291 B09216.44;35393 B09216.45;36032 B09216.48;36093 B09216.49;36281 B09216.27;36342 B09216.28;36514 B09216.31;36586 B09216.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07861 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1118297) 67108864, degreeTerms% "07861 1;07864 -1;18999 -1;19974 -1;20434 -1;20597 -1;23722 -1;23867 -1;23979 -1;24051 -1;27804 -2;28021 -2;29266 -2;29566 -2;33583 -2;33739 -2;34103 -2;34285 -2;35761 -1;35824 -1;36032 -1;36093 -1;36415 -1;36453 -1;36514 -1;36586 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07864 B09216.0;18999 B09216.62;19974 B09216.52;20434 B09216.65;20597 B09216.53;23722 B09216.5;23867 B09216.6;23979 B09216.66;24051 B09216.8;27804 B09216.69;28021 B09216.39;29266 B09216.40;29566 B09216.41;33583 B09216.13;33739 B09216.14;34103 B09216.15;34285 B09216.16;27804 B09216.70;28021 B09216.56;29266 B09216.61;29566 B09216.57;33583 B09216.21;33739 B09216.22;34103 B09216.23;34285 B09216.24;35761 B09216.71;35824 B09216.47;36032 B09216.48;36093 B09216.49;36415 B09216.29;36453 B09216.30;36514 B09216.31;36586 B09216.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07861 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-148675) 8388608, degreeTerms% "07861 1;07863 -1;20061 -1;20311 -1;20499 -1;20718 -1;23722 -1;23867 -1;23979 -1;24051 -1;29751 -2;29856 -2;30022 -2;30144 -2;33583 -2;33739 -2;34103 -2;34285 -2;36164 -1;36215 -1;36281 -1;36342 -1;36415 -1;36453 -1;36514 -1;36586 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07863 B09216.0;20061 B09216.1;20311 B09216.2;20499 B09216.3;20718 B09216.4;23722 B09216.5;23867 B09216.6;23979 B09216.66;24051 B09216.8;29751 B09216.9;29856 B09216.10;30022 B09216.75;30144 B09216.12;33583 B09216.13;33739 B09216.14;34103 B09216.15;34285 B09216.16;29751 B09216.17;29856 B09216.18;30022 B09216.74;30144 B09216.20;33583 B09216.21;33739 B09216.22;34103 B09216.23;34285 B09216.24;36164 B09216.25;36215 B09216.26;36281 B09216.27;36342 B09216.28;36415 B09216.29;36453 B09216.30;36514 B09216.31;36586 B09216.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07861 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1028253) 33554432, degreeTerms% "07861 1;07862 -1;24800 -1;25015 -1;25390 -1;25525 -1;27804 -1;28021 -1;29266 -1;29566 -1;29751 -1;29856 -1;30022 -1;30144 -1;33583 -1;33739 -1;34103 -1;34285 -1;33113 -1;35086 -1;35291 -1;35393 -1;35761 -1;35824 -1;36032 -1;36093 -1;36164 -1;36215 -1;36281 -1;36342 -1;36415 -1;36453 -1;36514 -1;36586 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07862 B09216.33;24800 B09216.34;25015 B09216.78;25390 B09216.36;25525 B09216.37;27804 B09216.69;28021 B09216.39;29266 B09216.40;29566 B09216.41;29751 B09216.9;29856 B09216.10;30022 B09216.75;30144 B09216.12;33583 B09216.13;33739 B09216.14;34103 B09216.15;34285 B09216.16;33113 B09216.42;35086 B09216.43;35291 B09216.44;35393 B09216.45;35761 B09216.71;35824 B09216.47;36032 B09216.48;36093 B09216.49;36164 B09216.25;36215 B09216.26;36281 B09216.27;36342 B09216.28;36415 B09216.29;36453 B09216.30;36514 B09216.31;36586 B09216.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (1028253) 33554432, degreeTerms% "07861 1;07862 -1;24800 -1;25015 -1;25390 -1;25525 -1;27804 -1;28021 -1;29266 -1;29566 -1;29751 -1;29856 -1;30022 -1;30144 -1;33583 -1;33739 -1;34103 -1;34285 -1;33113 -1;35086 -1;35291 -1;35393 -1;35761 -1;35824 -1;36032 -1;36093 -1;36164 -1;36215 -1;36281 -1;36342 -1;36415 -1;36453 -1;36514 -1;36586 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07867 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-203807) 8388608, degreeTerms% "07867 1;07872 -1;17197 -1;17592 -1;19979 -1;20598 -1;20314 -1;20720 -1;23871 -1;24053 -1;25017 -2;25528 -2;28031 -2;29569 -2;29858 -2;30145 -2;33740 -2;34286 -2;35087 -1;35394 -1;35825 -1;36094 -1;36216 -1;36343 -1;36526 -1;36637 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07872 B09216.80;17197 B09216.81;17592 B09216.82;19979 B09216.83;20598 B09216.84;20314 B09216.85;20720 B09216.86;23871 B09216.87;24053 B09216.88;25017 B09216.89;25528 B09216.90;28031 B09216.91;29569 B09216.92;29858 B09216.93;30145 B09216.94;33740 B09216.95;34286 B09216.96;25017 B09216.97;25528 B09216.98;28031 B09216.99;29569 B09216.100;29858 B09216.101;30145 B09216.102;33740 B09216.103;34286 B09216.104;35087 B09216.105;35394 B09216.106;35825 B09216.107;36094 B09216.108;36216 B09216.109;36343 B09216.110;36526 B09216.111;36637 B09216.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07867 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-61193) 2097152, degreeTerms% "07867 1;07871 -1;17352 -1;17592 -1;20436 -1;20598 -1;20502 -1;20720 -1;23983 -1;24053 -1;25392 -2;25528 -2;29269 -2;29569 -2;30024 -2;30145 -2;34104 -2;34286 -2;35292 -1;35394 -1;36033 -1;36094 -1;36282 -1;36343 -1;36587 -1;36637 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07871 B09216.80;17352 B09216.113;17592 B09216.82;20436 B09216.114;20598 B09216.84;20502 B09216.115;20720 B09216.86;23983 B09216.116;24053 B09216.88;25392 B09216.117;25528 B09216.90;29269 B09216.118;29569 B09216.92;30024 B09216.119;30145 B09216.94;34104 B09216.120;34286 B09216.96;25392 B09216.121;25528 B09216.98;29269 B09216.122;29569 B09216.100;30024 B09216.123;30145 B09216.102;34104 B09216.124;34286 B09216.104;35292 B09216.125;35394 B09216.106;36033 B09216.126;36094 B09216.108;36282 B09216.127;36343 B09216.110;36587 B09216.128;36637 B09216.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07867 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-519195) 16777216, degreeTerms% "07867 1;07870 -1;19492 -1;19979 -1;20436 -1;20598 -1;23728 -1;23871 -1;23983 -1;24053 -1;27879 -2;28031 -2;29269 -2;29569 -2;33584 -2;33740 -2;34104 -2;34286 -2;35774 -1;35825 -1;36033 -1;36094 -1;36454 -1;36526 -1;36587 -1;36637 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07870 B09216.80;19492 B09216.129;19979 B09216.83;20436 B09216.114;20598 B09216.84;23728 B09216.130;23871 B09216.87;23983 B09216.116;24053 B09216.88;27879 B09216.131;28031 B09216.91;29269 B09216.118;29569 B09216.92;33584 B09216.132;33740 B09216.95;34104 B09216.120;34286 B09216.96;27879 B09216.133;28031 B09216.99;29269 B09216.122;29569 B09216.100;33584 B09216.134;33740 B09216.103;34104 B09216.124;34286 B09216.104;35774 B09216.135;35825 B09216.107;36033 B09216.126;36094 B09216.108;36454 B09216.136;36526 B09216.111;36587 B09216.128;36637 B09216.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07867 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1881603) 67108864, degreeTerms% "07867 1;07869 -1;20064 -1;20314 -1;20502 -1;20720 -1;23728 -1;23871 -1;23983 -1;24053 -1;29754 -2;29858 -2;30024 -2;30145 -2;33584 -2;33740 -2;34104 -2;34286 -2;36165 -1;36216 -1;36282 -1;36343 -1;36454 -1;36526 -1;36587 -1;36637 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07869 B09216.80;20064 B09216.137;20314 B09216.85;20502 B09216.115;20720 B09216.86;23728 B09216.130;23871 B09216.87;23983 B09216.116;24053 B09216.88;29754 B09216.138;29858 B09216.93;30024 B09216.119;30145 B09216.94;33584 B09216.132;33740 B09216.95;34104 B09216.120;34286 B09216.96;29754 B09216.139;29858 B09216.101;30024 B09216.123;30145 B09216.102;33584 B09216.134;33740 B09216.103;34104 B09216.124;34286 B09216.104;36165 B09216.140;36216 B09216.109;36282 B09216.127;36343 B09216.110;36454 B09216.136;36526 B09216.111;36587 B09216.128;36637 B09216.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07867 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1714435) 67108864, degreeTerms% "07867 1;07868 -1;24801 -1;25017 -1;25392 -1;25528 -1;27879 -1;28031 -1;29269 -1;29569 -1;29754 -1;29858 -1;30024 -1;30145 -1;33584 -1;33740 -1;34104 -1;34286 -1;35003 -1;35087 -1;35292 -1;35394 -1;35774 -1;35825 -1;36033 -1;36094 -1;36165 -1;36216 -1;36282 -1;36343 -1;36454 -1;36526 -1;36587 -1;36637 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07868 B09216.141;24801 B09216.142;25017 B09216.89;25392 B09216.117;25528 B09216.90;27879 B09216.131;28031 B09216.91;29269 B09216.118;29569 B09216.92;29754 B09216.138;29858 B09216.93;30024 B09216.119;30145 B09216.94;33584 B09216.132;33740 B09216.95;34104 B09216.120;34286 B09216.96;35003 B09216.143;35087 B09216.105;35292 B09216.125;35394 B09216.106;35774 B09216.135;35825 B09216.107;36033 B09216.126;36094 B09216.108;36165 B09216.140;36216 B09216.109;36282 B09216.127;36343 B09216.110;36454 B09216.136;36526 B09216.111;36587 B09216.128;36637 B09216.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1714435) 67108864, degreeTerms% "07867 1;07868 -1;24801 -1;25017 -1;25392 -1;25528 -1;27879 -1;28031 -1;29269 -1;29569 -1;29754 -1;29858 -1;30024 -1;30145 -1;33584 -1;33740 -1;34104 -1;34286 -1;35003 -1;35087 -1;35292 -1;35394 -1;35774 -1;35825 -1;36033 -1;36094 -1;36165 -1;36216 -1;36282 -1;36343 -1;36454 -1;36526 -1;36587 -1;36637 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07873 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-968875) 67108864, degreeTerms% "07873 1;07878 -1;17198 -1;17593 -1;19980 -1;20599 -1;20316 -1;20722 -1;23872 -1;24054 -1;25018 -2;25529 -2;28032 -2;29570 -2;29860 -2;30148 -2;33742 -2;34288 -2;35089 -1;35396 -1;35827 -1;36096 -1;36219 -1;36346 -1;36527 -1;36638 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07878 B09216.80;17198 B09216.81;17593 B09216.82;19980 B09216.83;20599 B09216.84;20316 B09216.85;20722 B09216.86;23872 B09216.87;24054 B09216.88;25018 B09216.89;25529 B09216.90;28032 B09216.91;29570 B09216.92;29860 B09216.144;30148 B09216.94;33742 B09216.95;34288 B09216.96;25018 B09216.97;25529 B09216.98;28032 B09216.99;29570 B09216.100;29860 B09216.145;30148 B09216.102;33742 B09216.103;34288 B09216.104;35089 B09216.105;35396 B09216.106;35827 B09216.107;36096 B09216.108;36219 B09216.109;36346 B09216.110;36527 B09216.111;36638 B09216.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09312
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09328

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07873 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-66369) 67108864, degreeTerms% "07873 1;07877 -1;17356 -1;17593 -1;20437 -1;20599 -1;20507 -1;20722 -1;23984 -1;24054 -1;25393 -2;25529 -2;29270 -2;29570 -2;30026 -2;30148 -2;34105 -2;34288 -2;35293 -1;35396 -1;36034 -1;36096 -1;36284 -1;36346 -1;36588 -1;36638 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07877 B09216.80;17356 B09216.113;17593 B09216.82;20437 B09216.114;20599 B09216.84;20507 B09216.115;20722 B09216.86;23984 B09216.116;24054 B09216.88;25393 B09216.117;25529 B09216.90;29270 B09216.118;29570 B09216.92;30026 B09216.119;30148 B09216.94;34105 B09216.120;34288 B09216.96;25393 B09216.121;25529 B09216.98;29270 B09216.122;29570 B09216.100;30026 B09216.123;30148 B09216.102;34105 B09216.124;34288 B09216.104;35293 B09216.125;35396 B09216.106;36034 B09216.126;36096 B09216.108;36284 B09216.127;36346 B09216.110;36588 B09216.128;36638 B09216.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07873 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-739499) 67108864, degreeTerms% "07873 1;07876 -1;19470 -1;19980 -1;20437 -1;20599 -1;23729 -1;23872 -1;23984 -1;24054 -1;27869 -2;28032 -2;29270 -2;29570 -2;33585 -2;33742 -2;34105 -2;34288 -2;35775 -1;35827 -1;36034 -1;36096 -1;36455 -1;36527 -1;36588 -1;36638 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07876 B09216.80;19470 B09216.129;19980 B09216.83;20437 B09216.114;20599 B09216.84;23729 B09216.130;23872 B09216.87;23984 B09216.116;24054 B09216.88;27869 B09216.131;28032 B09216.91;29270 B09216.118;29570 B09216.92;33585 B09216.132;33742 B09216.95;34105 B09216.120;34288 B09216.96;27869 B09216.133;28032 B09216.99;29270 B09216.122;29570 B09216.100;33585 B09216.134;33742 B09216.103;34105 B09216.124;34288 B09216.104;35775 B09216.135;35827 B09216.107;36034 B09216.126;36096 B09216.108;36455 B09216.136;36527 B09216.111;36588 B09216.128;36638 B09216.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07873 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-274471) 33554432, degreeTerms% "07873 1;07875 -1;20066 -1;20316 -1;20507 -1;20722 -1;23729 -1;23872 -1;23984 -1;24054 -1;29757 -2;29860 -2;30026 -2;30148 -2;33585 -2;33742 -2;34105 -2;34288 -2;36167 -1;36219 -1;36284 -1;36346 -1;36455 -1;36527 -1;36588 -1;36638 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07875 B09216.80;20066 B09216.137;20316 B09216.85;20507 B09216.115;20722 B09216.86;23729 B09216.130;23872 B09216.87;23984 B09216.116;24054 B09216.88;29757 B09216.138;29860 B09216.144;30026 B09216.119;30148 B09216.94;33585 B09216.132;33742 B09216.95;34105 B09216.120;34288 B09216.96;29757 B09216.139;29860 B09216.145;30026 B09216.123;30148 B09216.102;33585 B09216.134;33742 B09216.103;34105 B09216.124;34288 B09216.104;36167 B09216.140;36219 B09216.109;36284 B09216.127;36346 B09216.110;36455 B09216.136;36527 B09216.111;36588 B09216.128;36638 B09216.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07873 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1376683) 67108864, degreeTerms% "07873 1;07874 -1;24803 -1;25018 -1;25393 -1;25529 -1;27869 -1;28032 -1;29270 -1;29570 -1;29757 -1;29860 -1;30026 -1;30148 -1;33585 -1;33742 -1;34105 -1;34288 -1;35004 -1;35089 -1;35293 -1;35396 -1;35775 -1;35827 -1;36034 -1;36096 -1;36167 -1;36219 -1;36284 -1;36346 -1;36455 -1;36527 -1;36588 -1;36638 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07874 B09216.141;24803 B09216.142;25018 B09216.89;25393 B09216.117;25529 B09216.90;27869 B09216.131;28032 B09216.91;29270 B09216.118;29570 B09216.92;29757 B09216.138;29860 B09216.144;30026 B09216.119;30148 B09216.94;33585 B09216.132;33742 B09216.95;34105 B09216.120;34288 B09216.96;35004 B09216.143;35089 B09216.105;35293 B09216.125;35396 B09216.106;35775 B09216.135;35827 B09216.107;36034 B09216.126;36096 B09216.108;36167 B09216.140;36219 B09216.109;36284 B09216.127;36346 B09216.110;36455 B09216.136;36527 B09216.111;36588 B09216.128;36638 B09216.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1376683) 67108864, degreeTerms% "07873 1;07874 -1;24803 -1;25018 -1;25393 -1;25529 -1;27869 -1;28032 -1;29270 -1;29570 -1;29757 -1;29860 -1;30026 -1;30148 -1;33585 -1;33742 -1;34105 -1;34288 -1;35004 -1;35089 -1;35293 -1;35396 -1;35775 -1;35827 -1;36034 -1;36096 -1;36167 -1;36219 -1;36284 -1;36346 -1;36455 -1;36527 -1;36588 -1;36638 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07879 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-371755) 33554432, degreeTerms% "07879 1;07884 -1;17199 -1;17594 -1;19981 -1;20601 -1;20315 -1;20721 -1;23873 -1;24055 -1;25019 -2;25531 -2;28035 -2;29573 -2;29859 -2;30147 -2;33743 -2;34289 -2;35090 -1;35397 -1;35828 -1;36097 -1;36218 -1;36345 -1;36528 -1;36639 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07884 B09216.80;17199 B09216.81;17594 B09216.82;19981 B09216.83;20601 B09216.84;20315 B09216.85;20721 B09216.86;23873 B09216.87;24055 B09216.88;25019 B09216.146;25531 B09216.90;28035 B09216.91;29573 B09216.92;29859 B09216.93;30147 B09216.94;33743 B09216.95;34289 B09216.96;25019 B09216.147;25531 B09216.98;28035 B09216.99;29573 B09216.100;29859 B09216.101;30147 B09216.102;33743 B09216.103;34289 B09216.104;35090 B09216.105;35397 B09216.106;35828 B09216.107;36097 B09216.108;36218 B09216.109;36345 B09216.110;36528 B09216.111;36639 B09216.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07879 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-81643) 8388608, degreeTerms% "07879 1;07883 -1;17357 -1;17594 -1;20438 -1;20601 -1;20506 -1;20721 -1;23985 -1;24055 -1;25395 -2;25531 -2;29272 -2;29573 -2;30025 -2;30147 -2;34106 -2;34289 -2;35294 -1;35397 -1;36035 -1;36097 -1;36283 -1;36345 -1;36589 -1;36639 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07883 B09216.80;17357 B09216.113;17594 B09216.82;20438 B09216.114;20601 B09216.84;20506 B09216.115;20721 B09216.86;23985 B09216.116;24055 B09216.88;25395 B09216.117;25531 B09216.90;29272 B09216.118;29573 B09216.92;30025 B09216.119;30147 B09216.94;34106 B09216.120;34289 B09216.96;25395 B09216.121;25531 B09216.98;29272 B09216.122;29573 B09216.100;30025 B09216.123;30147 B09216.102;34106 B09216.124;34289 B09216.104;35294 B09216.125;35397 B09216.106;36035 B09216.126;36097 B09216.108;36283 B09216.127;36345 B09216.110;36589 B09216.128;36639 B09216.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07879 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-589257) 67108864, degreeTerms% "07879 1;07882 -1;19494 -1;19981 -1;20438 -1;20601 -1;23730 -1;23873 -1;23985 -1;24055 -1;27882 -2;28035 -2;29272 -2;29573 -2;33586 -2;33743 -2;34106 -2;34289 -2;35776 -1;35828 -1;36035 -1;36097 -1;36456 -1;36528 -1;36589 -1;36639 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07882 B09216.80;19494 B09216.129;19981 B09216.83;20438 B09216.114;20601 B09216.84;23730 B09216.130;23873 B09216.87;23985 B09216.116;24055 B09216.88;27882 B09216.131;28035 B09216.91;29272 B09216.118;29573 B09216.92;33586 B09216.132;33743 B09216.95;34106 B09216.120;34289 B09216.96;27882 B09216.133;28035 B09216.99;29272 B09216.122;29573 B09216.100;33586 B09216.134;33743 B09216.103;34106 B09216.124;34289 B09216.104;35776 B09216.135;35828 B09216.107;36035 B09216.126;36097 B09216.108;36456 B09216.136;36528 B09216.111;36589 B09216.128;36639 B09216.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07879 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-210395) 33554432, degreeTerms% "07879 1;07881 -1;20065 -1;20315 -1;20506 -1;20721 -1;23730 -1;23873 -1;23985 -1;24055 -1;29755 -2;29859 -2;30025 -2;30147 -2;33586 -2;33743 -2;34106 -2;34289 -2;36166 -1;36218 -1;36283 -1;36345 -1;36456 -1;36528 -1;36589 -1;36639 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07881 B09216.80;20065 B09216.137;20315 B09216.85;20506 B09216.115;20721 B09216.86;23730 B09216.130;23873 B09216.87;23985 B09216.116;24055 B09216.88;29755 B09216.138;29859 B09216.93;30025 B09216.119;30147 B09216.94;33586 B09216.132;33743 B09216.95;34106 B09216.120;34289 B09216.96;29755 B09216.139;29859 B09216.101;30025 B09216.123;30147 B09216.102;33586 B09216.134;33743 B09216.103;34106 B09216.124;34289 B09216.104;36166 B09216.140;36218 B09216.109;36283 B09216.127;36345 B09216.110;36456 B09216.136;36528 B09216.111;36589 B09216.128;36639 B09216.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07879 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-410375) 67108864, degreeTerms% "07879 1;07880 -1;24804 -1;25019 -1;25395 -1;25531 -1;27882 -1;28035 -1;29272 -1;29573 -1;29755 -1;29859 -1;30025 -1;30147 -1;33586 -1;33743 -1;34106 -1;34289 -1;35005 -1;35090 -1;35294 -1;35397 -1;35776 -1;35828 -1;36035 -1;36097 -1;36166 -1;36218 -1;36283 -1;36345 -1;36456 -1;36528 -1;36589 -1;36639 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07880 B09216.141;24804 B09216.142;25019 B09216.146;25395 B09216.117;25531 B09216.90;27882 B09216.131;28035 B09216.91;29272 B09216.118;29573 B09216.92;29755 B09216.138;29859 B09216.93;30025 B09216.119;30147 B09216.94;33586 B09216.132;33743 B09216.95;34106 B09216.120;34289 B09216.96;35005 B09216.143;35090 B09216.105;35294 B09216.125;35397 B09216.106;35776 B09216.135;35828 B09216.107;36035 B09216.126;36097 B09216.108;36166 B09216.140;36218 B09216.109;36283 B09216.127;36345 B09216.110;36456 B09216.136;36528 B09216.111;36589 B09216.128;36639 B09216.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-410375) 67108864, degreeTerms% "07879 1;07880 -1;24804 -1;25019 -1;25395 -1;25531 -1;27882 -1;28035 -1;29272 -1;29573 -1;29755 -1;29859 -1;30025 -1;30147 -1;33586 -1;33743 -1;34106 -1;34289 -1;35005 -1;35090 -1;35294 -1;35397 -1;35776 -1;35828 -1;36035 -1;36097 -1;36166 -1;36218 -1;36283 -1;36345 -1;36456 -1;36528 -1;36589 -1;36639 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07885 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1016645) 67108864, degreeTerms% "07885 1;07891 -1;17200 -1;17595 -1;19982 -1;20602 -1;20318 -1;20723 -1;23874 -1;24056 -1;25018 -1;25530 -1;28034 -1;29572 -1;29860 -1;30149 -1;33744 -1;34290 -1;25020 -1;25532 -1;28036 -1;29574 -1;29861 -1;30150 -1;33745 -1;34291 -1;35091 -1;35398 -1;35829 -1;36098 -1;36220 -1;36347 -1;36529 -1;36640 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07891 B09216.80;17200 B09216.81;17595 B09216.82;19982 B09216.83;20602 B09216.84;20318 B09216.85;20723 B09216.86;23874 B09216.87;24056 B09216.88;25018 B09216.146;25530 B09216.90;28034 B09216.91;29572 B09216.92;29860 B09216.93;30149 B09216.94;33744 B09216.95;34290 B09216.96;25020 B09216.97;25532 B09216.98;28036 B09216.99;29574 B09216.100;29861 B09216.101;30150 B09216.102;33745 B09216.103;34291 B09216.104;35091 B09216.105;35398 B09216.106;35829 B09216.107;36098 B09216.108;36220 B09216.109;36347 B09216.110;36529 B09216.111;36640 B09216.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07885 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-856123) 67108864, degreeTerms% "07885 1;07890 -1;17358 -1;17595 -1;20439 -1;20602 -1;20508 -1;20723 -1;23986 -1;24056 -1;25394 -1;25530 -1;29271 -1;29572 -1;30027 -1;30149 -1;34107 -1;34290 -1;25396 -1;25532 -1;29273 -1;29574 -1;30028 -1;30150 -1;34108 -1;34291 -1;35295 -1;35398 -1;36036 -1;36098 -1;36285 -1;36347 -1;36590 -1;36640 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07890 B09216.80;17358 B09216.113;17595 B09216.82;20439 B09216.114;20602 B09216.84;20508 B09216.115;20723 B09216.86;23986 B09216.116;24056 B09216.88;25394 B09216.117;25530 B09216.90;29271 B09216.118;29572 B09216.92;30027 B09216.119;30149 B09216.94;34107 B09216.120;34290 B09216.96;25396 B09216.121;25532 B09216.98;29273 B09216.122;29574 B09216.100;30028 B09216.123;30150 B09216.102;34108 B09216.124;34291 B09216.104;35295 B09216.125;35398 B09216.106;36036 B09216.126;36098 B09216.108;36285 B09216.127;36347 B09216.110;36590 B09216.128;36640 B09216.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07885 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-582905) 33554432, degreeTerms% "07885 1;07889 -1;19493 -1;19982 -1;20439 -1;20602 -1;23731 -1;23874 -1;23986 -1;24056 -1;27880 -1;28034 -1;29271 -1;29572 -1;33587 -1;33744 -1;34107 -1;34290 -1;27881 -1;28036 -1;29273 -1;29574 -1;33588 -1;33745 -1;34108 -1;34291 -1;35777 -1;35829 -1;36036 -1;36098 -1;36457 -1;36529 -1;36590 -1;36640 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07889 B09216.80;19493 B09216.129;19982 B09216.83;20439 B09216.114;20602 B09216.84;23731 B09216.130;23874 B09216.87;23986 B09216.116;24056 B09216.88;27880 B09216.131;28034 B09216.91;29271 B09216.118;29572 B09216.92;33587 B09216.132;33744 B09216.95;34107 B09216.120;34290 B09216.96;27881 B09216.133;28036 B09216.99;29273 B09216.122;29574 B09216.100;33588 B09216.134;33745 B09216.103;34108 B09216.124;34291 B09216.104;35777 B09216.135;35829 B09216.107;36036 B09216.126;36098 B09216.108;36457 B09216.136;36529 B09216.111;36590 B09216.128;36640 B09216.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07885 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1539723) 67108864, degreeTerms% "07885 1;07888 -1;20067 -1;20318 -1;20508 -1;20723 -1;23731 -1;23874 -1;23986 -1;24056 -1;29756 -1;29860 -1;30027 -1;30149 -1;33587 -1;33744 -1;34107 -1;34290 -1;29758 -1;29861 -1;30028 -1;30150 -1;33588 -1;33745 -1;34108 -1;34291 -1;36168 -1;36220 -1;36285 -1;36347 -1;36457 -1;36529 -1;36590 -1;36640 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07888 B09216.80;20067 B09216.137;20318 B09216.85;20508 B09216.115;20723 B09216.86;23731 B09216.130;23874 B09216.87;23986 B09216.116;24056 B09216.88;29756 B09216.138;29860 B09216.93;30027 B09216.119;30149 B09216.94;33587 B09216.132;33744 B09216.95;34107 B09216.120;34290 B09216.96;29758 B09216.139;29861 B09216.101;30028 B09216.123;30150 B09216.102;33588 B09216.134;33745 B09216.103;34108 B09216.124;34291 B09216.104;36168 B09216.140;36220 B09216.109;36285 B09216.127;36347 B09216.110;36457 B09216.136;36529 B09216.111;36590 B09216.128;36640 B09216.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07885 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-432711) 33554432, degreeTerms% "07885 1;07887 -1;24802 -1;25018 -1;25394 -1;25530 -1;27880 -1;28034 -1;29271 -1;29572 -1;29756 -1;29860 -1;30027 -1;30149 -1;33587 -1;33744 -1;34107 -1;34290 -1;35006 -1;35091 -1;35295 -1;35398 -1;35777 -1;35829 -1;36036 -1;36098 -1;36168 -1;36220 -1;36285 -1;36347 -1;36457 -1;36529 -1;36590 -1;36640 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07887 B09216.80;24802 B09216.142;25018 B09216.146;25394 B09216.117;25530 B09216.90;27880 B09216.131;28034 B09216.91;29271 B09216.118;29572 B09216.92;29756 B09216.138;29860 B09216.93;30027 B09216.119;30149 B09216.94;33587 B09216.132;33744 B09216.95;34107 B09216.120;34290 B09216.96;35006 B09216.143;35091 B09216.105;35295 B09216.125;35398 B09216.106;35777 B09216.135;35829 B09216.107;36036 B09216.126;36098 B09216.108;36168 B09216.140;36220 B09216.109;36285 B09216.127;36347 B09216.110;36457 B09216.136;36529 B09216.111;36590 B09216.128;36640 B09216.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows09328
end
