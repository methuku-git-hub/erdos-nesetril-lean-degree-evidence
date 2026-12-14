module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows10752
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P054
public import ENReplay.Keys.P056
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows10816

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08956 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-24585) 2097152, degreeTerms% "08956 1;08960 -1;18579 -1;19676 -1;20395 -1;21002 -1;26470 -1;26922 -1;28970 -1;30834 -1;26789 -1;27137 -1;30947 -1;31106 -1;36830 -1;36924 -1;37933 -1;37987 -1;28733 -1;32809 -1;29956 -1;33892 -1;37162 -1;38772 -1;37523 -1;39813 -1;38974 -1;39065 -1;39836 -1;39873 -1;40063 -1;40168 -1;40245 -1;40321 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08960 B10752.17;18579 B10752.99;19676 B10752.20;20395 B10752.52;21002 B10752.21;26470 B10752.68;26922 B10752.24;28970 B10752.54;30834 B10752.25;26789 B10752.76;27137 B10752.28;30947 B10752.56;31106 B10752.29;36830 B10752.70;36924 B10752.32;37933 B10752.58;37987 B10752.33;28733 B10752.80;32809 B10752.36;29956 B10752.60;33892 B10752.37;37162 B10752.72;38772 B10752.40;37523 B10752.62;39813 B10752.109;38974 B10752.78;39065 B10752.44;39836 B10752.64;39873 B10752.45;40063 B10752.74;40168 B10752.48;40245 B10752.66;40321 B10752.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08956 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-910061) 67108864, degreeTerms% "08956 1;08959 -1;22509 -1;22856 -1;26464 -1;26914 -1;26470 -1;26922 -1;28970 -1;30834 -1;30336 -1;30673 -1;36822 -1;36916 -1;36830 -1;36924 -1;37933 -1;37987 -1;37019 -1;38200 -1;37144 -1;38764 -1;37162 -1;38772 -1;37523 -1;39813 -1;39923 -1;39984 -1;40057 -1;40162 -1;40063 -1;40168 -1;40245 -1;40321 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08959 B10752.17;22509 B10752.67;22856 B10752.22;26464 B10752.53;26914 B10752.23;26470 B10752.68;26922 B10752.24;28970 B10752.54;30834 B10752.25;30336 B10752.69;30673 B10752.30;36822 B10752.57;36916 B10752.31;36830 B10752.70;36924 B10752.32;37933 B10752.58;37987 B10752.33;37019 B10752.71;38200 B10752.38;37144 B10752.61;38764 B10752.107;37162 B10752.72;38772 B10752.40;37523 B10752.62;39813 B10752.109;39923 B10752.73;39984 B10752.46;40057 B10752.65;40162 B10752.47;40063 B10752.74;40168 B10752.48;40245 B10752.66;40321 B10752.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08956 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-739903) 67108864, degreeTerms% "08956 1;08958 -1;22587 -1;23086 -1;26783 -1;27128 -1;26789 -1;27137 -1;30947 -1;31106 -1;30336 -1;30673 -1;36822 -1;36916 -1;36830 -1;36924 -1;37933 -1;37987 -1;38363 -1;38414 -1;38965 -1;39056 -1;38974 -1;39065 -1;39836 -1;39873 -1;39923 -1;39984 -1;40057 -1;40162 -1;40063 -1;40168 -1;40245 -1;40321 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08958 B10752.17;22587 B10752.75;23086 B10752.26;26783 B10752.55;27128 B10752.27;26789 B10752.76;27137 B10752.28;30947 B10752.56;31106 B10752.29;30336 B10752.69;30673 B10752.30;36822 B10752.57;36916 B10752.31;36830 B10752.70;36924 B10752.32;37933 B10752.58;37987 B10752.33;38363 B10752.77;38414 B10752.42;38965 B10752.63;39056 B10752.43;38974 B10752.78;39065 B10752.44;39836 B10752.64;39873 B10752.45;39923 B10752.73;39984 B10752.46;40057 B10752.65;40162 B10752.47;40063 B10752.74;40168 B10752.48;40245 B10752.66;40321 B10752.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08956 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-969079) 67108864, degreeTerms% "08956 1;08957 -1;28112 -1;32563 -1;28725 -1;32791 -1;28733 -1;32809 -1;29956 -1;33892 -1;37019 -1;38200 -1;37144 -1;38764 -1;37162 -1;38772 -1;37523 -1;39813 -1;38363 -1;38414 -1;38965 -1;39056 -1;38974 -1;39065 -1;39836 -1;39873 -1;39923 -1;39984 -1;40057 -1;40162 -1;40063 -1;40168 -1;40245 -1;40321 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08957 B10752.17;28112 B10752.79;32563 B10752.34;28725 B10752.59;32791 B10752.35;28733 B10752.80;32809 B10752.36;29956 B10752.60;33892 B10752.37;37019 B10752.71;38200 B10752.38;37144 B10752.61;38764 B10752.107;37162 B10752.72;38772 B10752.40;37523 B10752.62;39813 B10752.109;38363 B10752.77;38414 B10752.42;38965 B10752.63;39056 B10752.43;38974 B10752.78;39065 B10752.44;39836 B10752.64;39873 B10752.45;39923 B10752.73;39984 B10752.46;40057 B10752.65;40162 B10752.47;40063 B10752.74;40168 B10752.48;40245 B10752.66;40321 B10752.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03428 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3378227) 67108864, degreeTerms% "03428 1;03431 -1;08969 -1;10792 -1;10842 -1;11670 -1;13440 -1;14147 -1;14219 -1;14450 -1;13866 -1;14939 -1;14979 -1;15328 -1;15477 -1;15599 -1;15617 -1;15769 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03431 B10752.0;08969 B10752.81;10792 B10752.82;10842 B10752.83;11670 B10752.84;13440 B10752.102;14147 B10752.86;14219 B10752.87;14450 B10752.88;13866 B10752.5;14939 B10752.6;14979 B10752.7;15328 B10752.8;15477 B10752.105;15599 B10752.14;15617 B10752.15;15769 B10752.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03428 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3338125) 33554432, degreeTerms% "03428 1;03440 -1;06900 -1;10792 -1;08188 -1;11670 -1;10821 -1;14147 -1;11714 -1;14450 -1;13256 -1;14939 -1;14575 -1;15328 -1;15027 -1;15599 -1;15378 -1;15769 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03440 B10752.0;06900 B10752.89;08188 B10752.90;10792 B10752.82;11670 B10752.84;10821 B10752.106;11714 B10752.92;14147 B10752.86;14450 B10752.88;13256 B10752.2;14575 B10752.123;14939 B10752.6;15328 B10752.8;15027 B10752.10;15378 B10752.118;15599 B10752.14;15769 B10752.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03428 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-152003) 16777216, degreeTerms% "03428 1;03435 -1;06926 -1;10842 -1;08188 -1;11670 -1;10861 -1;14219 -1;11714 -1;14450 -1;13179 -1;14979 -1;14575 -1;15328 -1;15003 -1;15617 -1;15378 -1;15769 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03435 B10752.0;06926 B10752.94;08188 B10752.90;10842 B10752.83;11670 B10752.84;10861 B10752.113;11714 B10752.92;14219 B10752.87;14450 B10752.88;13179 B10752.3;14575 B10752.123;14979 B10752.7;15328 B10752.8;15003 B10752.117;15378 B10752.118;15617 B10752.15;15769 B10752.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03428 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-58301) 8388608, degreeTerms% "03428 1;03430 -1;09071 -1;13440 -1;10821 -1;14147 -1;10861 -1;14219 -1;11714 -1;14450 -1;14001 -1;15477 -1;15027 -1;15599 -1;15003 -1;15617 -1;15378 -1;15769 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03430 B10752.0;09071 B10752.96;10821 B10752.106;10861 B10752.113;11714 B10752.92;13440 B10752.102;14147 B10752.86;14219 B10752.87;14450 B10752.88;14001 B10752.116;15027 B10752.10;15003 B10752.117;15378 B10752.118;15477 B10752.105;15599 B10752.14;15617 B10752.15;15769 B10752.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03428 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-891005) 67108864, degreeTerms% "03428 1;03429 -1;12052 -1;13866 -1;13256 -1;14939 -1;13179 -1;14979 -1;14575 -1;15328 -1;14001 -1;15477 -1;15027 -1;15599 -1;15003 -1;15617 -1;15378 -1;15769 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03429 B10752.0;12052 B10752.124;13256 B10752.2;13179 B10752.3;14575 B10752.123;13866 B10752.5;14939 B10752.6;14979 B10752.7;15328 B10752.8;14001 B10752.116;15027 B10752.10;15003 B10752.117;15378 B10752.118;15477 B10752.105;15599 B10752.14;15617 B10752.15;15769 B10752.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08963 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-167431) 8388608, degreeTerms% "08963 1;08969 -1;17831 -1;19670 -1;19677 -1;21003 -1;22860 -1;26915 -1;26924 -1;30835 -1;23082 -1;27127 -1;27135 -1;31105 -1;30676 -1;36917 -1;36925 -1;37988 -1;32564 -1;32792 -1;32817 -1;33893 -1;38201 -1;38765 -1;38773 -1;39814 -1;38413 -1;39055 -1;39064 -1;39872 -1;39985 -1;40163 -1;40169 -1;40322 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08969 B10752.17;17831 B10752.18;19670 B10752.19;19677 B10752.20;21003 B10752.21;22860 B10752.22;26915 B10752.23;26924 B10752.24;30835 B10752.25;23082 B10752.26;27127 B10752.27;27135 B10752.28;31105 B10752.29;30676 B10752.30;36917 B10752.31;36925 B10752.32;37988 B10752.33;32564 B10752.34;32792 B10752.35;32817 B10752.36;33893 B10752.37;38201 B10752.38;38765 B10752.107;38773 B10752.40;39814 B10752.109;38413 B10752.42;39055 B10752.43;39064 B10752.44;39872 B10752.45;39985 B10752.46;40163 B10752.47;40169 B10752.48;40322 B10752.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08963 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-49843) 2097152, degreeTerms% "08963 1;08968 -1;18566 -1;19670 -1;20396 -1;21003 -1;26465 -1;26915 -1;28972 -1;30835 -1;26781 -1;27127 -1;30946 -1;31105 -1;36823 -1;36917 -1;37934 -1;37988 -1;28726 -1;32792 -1;29957 -1;33893 -1;37145 -1;38765 -1;37524 -1;39814 -1;38964 -1;39055 -1;39835 -1;39872 -1;40058 -1;40163 -1;40246 -1;40322 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08968 B10752.17;18566 B10752.51;19670 B10752.19;20396 B10752.52;21003 B10752.21;26465 B10752.53;26915 B10752.23;28972 B10752.54;30835 B10752.25;26781 B10752.55;27127 B10752.27;30946 B10752.56;31105 B10752.29;36823 B10752.57;36917 B10752.31;37934 B10752.58;37988 B10752.33;28726 B10752.59;32792 B10752.35;29957 B10752.60;33893 B10752.37;37145 B10752.61;38765 B10752.107;37524 B10752.62;39814 B10752.109;38964 B10752.63;39055 B10752.43;39835 B10752.64;39872 B10752.45;40058 B10752.65;40163 B10752.47;40246 B10752.66;40322 B10752.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08963 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1584365) 67108864, degreeTerms% "08963 1;08967 -1;18586 -1;19677 -1;20396 -1;21003 -1;26472 -1;26924 -1;28972 -1;30835 -1;26787 -1;27135 -1;30946 -1;31105 -1;36831 -1;36925 -1;37934 -1;37988 -1;28748 -1;32817 -1;29957 -1;33893 -1;37170 -1;38773 -1;37524 -1;39814 -1;38973 -1;39064 -1;39835 -1;39872 -1;40064 -1;40169 -1;40246 -1;40322 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08967 B10752.17;18586 B10752.99;19677 B10752.20;20396 B10752.52;21003 B10752.21;26472 B10752.68;26924 B10752.24;28972 B10752.54;30835 B10752.25;26787 B10752.76;27135 B10752.28;30946 B10752.56;31105 B10752.29;36831 B10752.70;36925 B10752.32;37934 B10752.58;37988 B10752.33;28748 B10752.80;32817 B10752.36;29957 B10752.60;33893 B10752.37;37170 B10752.72;38773 B10752.40;37524 B10752.62;39814 B10752.109;38973 B10752.78;39064 B10752.44;39835 B10752.64;39872 B10752.45;40064 B10752.74;40169 B10752.48;40246 B10752.66;40322 B10752.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08963 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1124681) 67108864, degreeTerms% "08963 1;08966 -1;22513 -1;22860 -1;26465 -1;26915 -1;26472 -1;26924 -1;28972 -1;30835 -1;30339 -1;30676 -1;36823 -1;36917 -1;36831 -1;36925 -1;37934 -1;37988 -1;37020 -1;38201 -1;37145 -1;38765 -1;37170 -1;38773 -1;37524 -1;39814 -1;39924 -1;39985 -1;40058 -1;40163 -1;40064 -1;40169 -1;40246 -1;40322 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08966 B10752.17;22513 B10752.67;22860 B10752.22;26465 B10752.53;26915 B10752.23;26472 B10752.68;26924 B10752.24;28972 B10752.54;30835 B10752.25;30339 B10752.69;30676 B10752.30;36823 B10752.57;36917 B10752.31;36831 B10752.70;36925 B10752.32;37934 B10752.58;37988 B10752.33;37020 B10752.71;38201 B10752.38;37145 B10752.61;38765 B10752.107;37170 B10752.72;38773 B10752.40;37524 B10752.62;39814 B10752.109;39924 B10752.73;39985 B10752.46;40058 B10752.65;40163 B10752.47;40064 B10752.74;40169 B10752.48;40246 B10752.66;40322 B10752.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08963 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-774375) 67108864, degreeTerms% "08963 1;08965 -1;22583 -1;23082 -1;26781 -1;27127 -1;26787 -1;27135 -1;30946 -1;31105 -1;30339 -1;30676 -1;36823 -1;36917 -1;36831 -1;36925 -1;37934 -1;37988 -1;38362 -1;38413 -1;38964 -1;39055 -1;38973 -1;39064 -1;39835 -1;39872 -1;39924 -1;39985 -1;40058 -1;40163 -1;40064 -1;40169 -1;40246 -1;40322 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08965 B10752.17;22583 B10752.75;23082 B10752.26;26781 B10752.55;27127 B10752.27;26787 B10752.76;27135 B10752.28;30946 B10752.56;31105 B10752.29;30339 B10752.69;30676 B10752.30;36823 B10752.57;36917 B10752.31;36831 B10752.70;36925 B10752.32;37934 B10752.58;37988 B10752.33;38362 B10752.77;38413 B10752.42;38964 B10752.63;39055 B10752.43;38973 B10752.78;39064 B10752.44;39835 B10752.64;39872 B10752.45;39924 B10752.73;39985 B10752.46;40058 B10752.65;40163 B10752.47;40064 B10752.74;40169 B10752.48;40246 B10752.66;40322 B10752.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08963 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1529205) 67108864, degreeTerms% "08963 1;08964 -1;28113 -1;32564 -1;28726 -1;32792 -1;28748 -1;32817 -1;29957 -1;33893 -1;37020 -1;38201 -1;37145 -1;38765 -1;37170 -1;38773 -1;37524 -1;39814 -1;38362 -1;38413 -1;38964 -1;39055 -1;38973 -1;39064 -1;39835 -1;39872 -1;39924 -1;39985 -1;40058 -1;40163 -1;40064 -1;40169 -1;40246 -1;40322 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08964 B10752.17;28113 B10752.79;32564 B10752.34;28726 B10752.59;32792 B10752.35;28748 B10752.80;32817 B10752.36;29957 B10752.60;33893 B10752.37;37020 B10752.71;38201 B10752.38;37145 B10752.61;38765 B10752.107;37170 B10752.72;38773 B10752.40;37524 B10752.62;39814 B10752.109;38362 B10752.77;38413 B10752.42;38964 B10752.63;39055 B10752.43;38973 B10752.78;39064 B10752.44;39835 B10752.64;39872 B10752.45;39924 B10752.73;39985 B10752.46;40058 B10752.65;40163 B10752.47;40064 B10752.74;40169 B10752.48;40246 B10752.66;40322 B10752.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03511 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-228199) 33554432, degreeTerms% "03511 1;03513 -1;08975 -1;10896 -2;11754 -1;13393 -1;14304 -2;14484 -1;13900 -1;15107 -2;15416 -1;15426 -1;15696 -2;15796 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03513 B10752.0;08975 B10752.96;10896 B10752.91;10896 B10752.113;11754 B10752.92;13393 B10752.85;14304 B10752.86;14304 B10752.87;14484 B10752.88;13900 B10752.9;15107 B10752.93;15107 B10752.117;15416 B10752.110;15426 B10752.13;15696 B10752.14;15696 B10752.15;15796 B10752.16"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10816
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10832

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03511 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-102693) 67108864, degreeTerms% "03511 1;03517 -1;07008 -1;10896 -1;08225 -1;11754 -1;10894 -1;14304 -1;11753 -1;14484 -1;13385 -1;15107 -1;14594 -1;15416 -1;15103 -1;15696 -1;15413 -1;15796 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03517 B10752.125;07008 B10752.89;08225 B10752.90;10894 B10752.82;11753 B10752.84;10896 B10752.91;11754 B10752.92;14304 B10752.86;14484 B10752.88;13385 B10752.2;14594 B10752.4;15103 B10752.6;15413 B10752.8;15107 B10752.93;15416 B10752.110;15696 B10752.14;15796 B10752.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-102693) 67108864, degreeTerms% "03511 1;03517 -1;07008 -1;10896 -1;08225 -1;11754 -1;10894 -1;14304 -1;11753 -1;14484 -1;13385 -1;15107 -1;14594 -1;15416 -1;15103 -1;15696 -1;15413 -1;15796 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03511 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-936921) 67108864, degreeTerms% "03511 1;03514 -1;08973 -1;13393 -1;10894 -2;14304 -2;11753 -1;14484 -1;13897 -1;15426 -1;15103 -2;15696 -2;15413 -1;15796 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03514 B10752.0;08973 B10752.81;10894 B10752.82;10894 B10752.83;11753 B10752.84;13393 B10752.85;14304 B10752.86;14304 B10752.87;14484 B10752.88;13897 B10752.5;15103 B10752.6;15103 B10752.7;15413 B10752.8;15426 B10752.13;15696 B10752.14;15696 B10752.15;15796 B10752.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03511 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-63413) 16777216, degreeTerms% "03511 1;03512 -1;12134 -1;13900 -1;13385 -2;15107 -2;14594 -1;15416 -1;13897 -1;15426 -1;15103 -2;15696 -2;15413 -1;15796 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03512 B10752.0;12134 B10752.1;13385 B10752.2;13385 B10752.3;14594 B10752.4;13897 B10752.5;15103 B10752.6;15103 B10752.7;15413 B10752.8;13900 B10752.9;15107 B10752.93;15107 B10752.117;15416 B10752.110;15426 B10752.13;15696 B10752.14;15696 B10752.15;15796 B10752.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08970 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (33653) 67108864, degreeTerms% "08970 1;08975 -1;17832 -1;19681 -2;21004 -1;22843 -1;26928 -2;30837 -1;23087 -1;27151 -2;31116 -1;30659 -1;36930 -2;37989 -1;32584 -1;32849 -2;33929 -1;38202 -1;38776 -2;39815 -1;38415 -1;39068 -2;39874 -1;39986 -1;40172 -2;40323 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08975 B10752.17;17832 B10752.18;19681 B10752.19;19681 B10752.20;21004 B10752.21;22843 B10752.22;26928 B10752.23;26928 B10752.24;30837 B10752.25;23087 B10752.26;27151 B10752.27;27151 B10752.28;31116 B10752.29;30659 B10752.30;36930 B10752.31;36930 B10752.32;37989 B10752.33;32584 B10752.34;32849 B10752.35;32849 B10752.36;33929 B10752.37;38202 B10752.38;38776 B10752.39;38776 B10752.40;39815 B10752.41;38415 B10752.42;39068 B10752.43;39068 B10752.44;39874 B10752.45;39986 B10752.46;40172 B10752.47;40172 B10752.48;40323 B10752.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08970 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-371519) 67108864, degreeTerms% "08970 1;08974 -1;18602 -1;19681 -1;20411 -1;21004 -1;26466 -1;26928 -1;28997 -1;30837 -1;26794 -1;27151 -1;30949 -1;31116 -1;36825 -1;36930 -1;37937 -1;37989 -1;28774 -1;32849 -1;29985 -1;33929 -1;37195 -1;38776 -1;37539 -1;39815 -1;38977 -1;39068 -1;39837 -1;39874 -1;40067 -1;40172 -1;40247 -1;40323 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08974 B10752.50;18602 B10752.51;19681 B10752.19;20411 B10752.52;21004 B10752.21;26466 B10752.97;26928 B10752.23;28997 B10752.54;30837 B10752.25;26794 B10752.55;27151 B10752.27;30949 B10752.56;31116 B10752.29;36825 B10752.98;36930 B10752.31;37937 B10752.58;37989 B10752.33;28774 B10752.59;32849 B10752.35;29985 B10752.60;33929 B10752.37;37195 B10752.61;38776 B10752.39;37539 B10752.62;39815 B10752.41;38977 B10752.63;39068 B10752.43;39837 B10752.64;39874 B10752.45;40067 B10752.65;40172 B10752.47;40247 B10752.66;40323 B10752.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-371519) 67108864, degreeTerms% "08970 1;08974 -1;18602 -1;19681 -1;20411 -1;21004 -1;26466 -1;26928 -1;28997 -1;30837 -1;26794 -1;27151 -1;30949 -1;31116 -1;36825 -1;36930 -1;37937 -1;37989 -1;28774 -1;32849 -1;29985 -1;33929 -1;37195 -1;38776 -1;37539 -1;39815 -1;38977 -1;39068 -1;39837 -1;39874 -1;40067 -1;40172 -1;40247 -1;40323 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08970 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-782133) 67108864, degreeTerms% "08970 1;08973 -1;22500 -1;22843 -1;26466 -2;26928 -2;28997 -1;30837 -1;30324 -1;30659 -1;36825 -2;36930 -2;37937 -1;37989 -1;37030 -1;38202 -1;37195 -2;38776 -2;37539 -1;39815 -1;39925 -1;39986 -1;40067 -2;40172 -2;40247 -1;40323 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08973 B10752.17;22500 B10752.67;22843 B10752.22;26466 B10752.97;26928 B10752.23;26466 B10752.126;26928 B10752.24;28997 B10752.54;30837 B10752.25;30324 B10752.69;30659 B10752.30;36825 B10752.98;36930 B10752.31;36825 B10752.127;36930 B10752.32;37937 B10752.58;37989 B10752.33;37030 B10752.71;38202 B10752.38;37195 B10752.61;38776 B10752.39;37195 B10752.72;38776 B10752.40;37539 B10752.62;39815 B10752.41;39925 B10752.73;39986 B10752.46;40067 B10752.65;40172 B10752.47;40067 B10752.74;40172 B10752.48;40247 B10752.66;40323 B10752.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08970 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (31665) 67108864, degreeTerms% "08970 1;08972 -1;22588 -1;23087 -1;26794 -2;27151 -2;30949 -1;31116 -1;30324 -1;30659 -1;36825 -2;36930 -2;37937 -1;37989 -1;38364 -1;38415 -1;38977 -2;39068 -2;39837 -1;39874 -1;39925 -1;39986 -1;40067 -2;40172 -2;40247 -1;40323 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08972 B10752.17;22588 B10752.75;23087 B10752.26;26794 B10752.55;27151 B10752.27;26794 B10752.76;27151 B10752.28;30949 B10752.56;31116 B10752.29;30324 B10752.69;30659 B10752.30;36825 B10752.98;36930 B10752.31;36825 B10752.127;36930 B10752.32;37937 B10752.58;37989 B10752.33;38364 B10752.77;38415 B10752.42;38977 B10752.63;39068 B10752.43;38977 B10752.78;39068 B10752.44;39837 B10752.64;39874 B10752.45;39925 B10752.73;39986 B10752.46;40067 B10752.65;40172 B10752.47;40067 B10752.74;40172 B10752.48;40247 B10752.66;40323 B10752.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08970 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-6835) 2097152, degreeTerms% "08970 1;08971 -1;28134 -1;32584 -1;28774 -2;32849 -2;29985 -1;33929 -1;37030 -1;38202 -1;37195 -2;38776 -2;37539 -1;39815 -1;38364 -1;38415 -1;38977 -2;39068 -2;39837 -1;39874 -1;39925 -1;39986 -1;40067 -2;40172 -2;40247 -1;40323 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08971 B10752.17;28134 B10752.79;32584 B10752.34;28774 B10752.59;32849 B10752.35;28774 B10752.80;32849 B10752.36;29985 B10752.60;33929 B10752.37;37030 B10752.71;38202 B10752.38;37195 B10752.61;38776 B10752.39;37195 B10752.72;38776 B10752.40;37539 B10752.62;39815 B10752.41;38364 B10752.77;38415 B10752.42;38977 B10752.63;39068 B10752.43;38977 B10752.78;39068 B10752.44;39837 B10752.64;39874 B10752.45;39925 B10752.73;39986 B10752.46;40067 B10752.65;40172 B10752.47;40067 B10752.74;40172 B10752.48;40247 B10752.66;40323 B10752.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08976 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-661817) 67108864, degreeTerms% "08976 1;08981 -1;17833 -1;19683 -2;21006 -1;22846 -1;26930 -2;30839 -1;23089 -1;27152 -2;31117 -1;30662 -1;36931 -2;37990 -1;32582 -1;32847 -2;33927 -1;38203 -1;38777 -2;39816 -1;38416 -1;39069 -2;39875 -1;39987 -1;40173 -2;40324 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08981 B10752.17;17833 B10752.18;19683 B10752.19;19683 B10752.20;21006 B10752.21;22846 B10752.22;26930 B10752.23;26930 B10752.24;30839 B10752.25;23089 B10752.26;27152 B10752.27;27152 B10752.28;31117 B10752.29;30662 B10752.30;36931 B10752.31;36931 B10752.32;37990 B10752.33;32582 B10752.34;32847 B10752.35;32847 B10752.36;33927 B10752.37;38203 B10752.38;38777 B10752.39;38777 B10752.40;39816 B10752.41;38416 B10752.42;39069 B10752.43;39069 B10752.44;39875 B10752.45;39987 B10752.46;40173 B10752.47;40173 B10752.48;40324 B10752.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08976 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-225683) 33554432, degreeTerms% "08976 1;08980 -1;18603 -1;19683 -1;20412 -1;21006 -1;26468 -1;26930 -1;28998 -1;30839 -1;26795 -1;27152 -1;30950 -1;31117 -1;36827 -1;36931 -1;37938 -1;37990 -1;28771 -1;32847 -1;29983 -1;33927 -1;37196 -1;38777 -1;37540 -1;39816 -1;38978 -1;39069 -1;39838 -1;39875 -1;40068 -1;40173 -1;40248 -1;40324 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08980 B10752.50;18603 B10752.51;19683 B10752.19;20412 B10752.52;21006 B10752.21;26468 B10752.97;26930 B10752.23;28998 B10752.54;30839 B10752.25;26795 B10752.55;27152 B10752.27;30950 B10752.56;31117 B10752.29;36827 B10752.98;36931 B10752.31;37938 B10752.58;37990 B10752.33;28771 B10752.59;32847 B10752.35;29983 B10752.60;33927 B10752.37;37196 B10752.61;38777 B10752.39;37540 B10752.62;39816 B10752.41;38978 B10752.63;39069 B10752.43;39838 B10752.64;39875 B10752.45;40068 B10752.65;40173 B10752.47;40248 B10752.66;40324 B10752.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-225683) 33554432, degreeTerms% "08976 1;08980 -1;18603 -1;19683 -1;20412 -1;21006 -1;26468 -1;26930 -1;28998 -1;30839 -1;26795 -1;27152 -1;30950 -1;31117 -1;36827 -1;36931 -1;37938 -1;37990 -1;28771 -1;32847 -1;29983 -1;33927 -1;37196 -1;38777 -1;37540 -1;39816 -1;38978 -1;39069 -1;39838 -1;39875 -1;40068 -1;40173 -1;40248 -1;40324 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08976 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1483805) 67108864, degreeTerms% "08976 1;08979 -1;22502 -1;22846 -1;26468 -2;26930 -2;28998 -1;30839 -1;30326 -1;30662 -1;36827 -2;36931 -2;37938 -1;37990 -1;37031 -1;38203 -1;37196 -2;38777 -2;37540 -1;39816 -1;39926 -1;39987 -1;40068 -2;40173 -2;40248 -1;40324 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08979 B10752.17;22502 B10752.67;22846 B10752.22;26468 B10752.97;26930 B10752.23;26468 B10752.126;26930 B10752.24;28998 B10752.54;30839 B10752.25;30326 B10752.69;30662 B10752.30;36827 B10752.98;36931 B10752.31;36827 B10752.127;36931 B10752.32;37938 B10752.58;37990 B10752.33;37031 B10752.71;38203 B10752.38;37196 B10752.61;38777 B10752.39;37196 B10752.72;38777 B10752.40;37540 B10752.62;39816 B10752.41;39926 B10752.73;39987 B10752.46;40068 B10752.65;40173 B10752.47;40068 B10752.74;40173 B10752.48;40248 B10752.66;40324 B10752.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08976 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-185811) 33554432, degreeTerms% "08976 1;08978 -1;22589 -1;23089 -1;26795 -2;27152 -2;30950 -1;31117 -1;30326 -1;30662 -1;36827 -2;36931 -2;37938 -1;37990 -1;38365 -1;38416 -1;38978 -2;39069 -2;39838 -1;39875 -1;39926 -1;39987 -1;40068 -2;40173 -2;40248 -1;40324 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08978 B10752.17;22589 B10752.75;23089 B10752.26;26795 B10752.55;27152 B10752.27;26795 B10752.76;27152 B10752.28;30950 B10752.56;31117 B10752.29;30326 B10752.69;30662 B10752.30;36827 B10752.98;36931 B10752.31;36827 B10752.127;36931 B10752.32;37938 B10752.58;37990 B10752.33;38365 B10752.77;38416 B10752.42;38978 B10752.63;39069 B10752.43;38978 B10752.78;39069 B10752.44;39838 B10752.64;39875 B10752.45;39926 B10752.73;39987 B10752.46;40068 B10752.65;40173 B10752.47;40068 B10752.74;40173 B10752.48;40248 B10752.66;40324 B10752.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08976 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-588367) 67108864, degreeTerms% "08976 1;08977 -1;28131 -1;32582 -1;28771 -2;32847 -2;29983 -1;33927 -1;37031 -1;38203 -1;37196 -2;38777 -2;37540 -1;39816 -1;38365 -1;38416 -1;38978 -2;39069 -2;39838 -1;39875 -1;39926 -1;39987 -1;40068 -2;40173 -2;40248 -1;40324 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08977 B10752.17;28131 B10752.79;32582 B10752.34;28771 B10752.59;32847 B10752.35;28771 B10752.80;32847 B10752.36;29983 B10752.60;33927 B10752.37;37031 B10752.71;38203 B10752.38;37196 B10752.61;38777 B10752.39;37196 B10752.72;38777 B10752.40;37540 B10752.62;39816 B10752.41;38365 B10752.77;38416 B10752.42;38978 B10752.63;39069 B10752.43;38978 B10752.78;39069 B10752.44;39838 B10752.64;39875 B10752.45;39926 B10752.73;39987 B10752.46;40068 B10752.65;40173 B10752.47;40068 B10752.74;40173 B10752.48;40248 B10752.66;40324 B10752.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10832
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10848

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03326 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-9747) 67108864, degreeTerms% "03326 1;03328 -1;08987 -1;10784 -2;11634 -1;13409 -1;14092 -2;14417 -1;13925 -1;14945 -2;15286 -1;15453 -1;15561 -2;15735 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03328 B10752.0;08987 B10752.96;10784 B10752.106;10784 B10752.95;11634 B10752.92;13409 B10752.102;14092 B10752.86;14092 B10752.87;14417 B10752.88;13925 B10752.9;14945 B10752.10;14945 B10752.11;15286 B10752.110;15453 B10752.105;15561 B10752.14;15561 B10752.15;15735 B10752.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03326 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (36987) 8388608, degreeTerms% "03326 1;03332 -1;06852 -1;10784 -1;08155 -1;11634 -1;10783 -1;14092 -1;11633 -1;14417 -1;13229 -1;14945 -1;14549 -1;15286 -1;14942 -1;15561 -1;15283 -1;15735 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03332 B10752.125;06852 B10752.89;08155 B10752.90;10783 B10752.100;11633 B10752.84;10784 B10752.106;11634 B10752.92;14092 B10752.86;14417 B10752.88;13229 B10752.2;14549 B10752.4;14942 B10752.103;15283 B10752.8;14945 B10752.10;15286 B10752.110;15561 B10752.14;15735 B10752.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (36987) 8388608, degreeTerms% "03326 1;03332 -1;06852 -1;10784 -1;08155 -1;11634 -1;10783 -1;14092 -1;11633 -1;14417 -1;13229 -1;14945 -1;14549 -1;15286 -1;14942 -1;15561 -1;15283 -1;15735 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03326 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1382779) 67108864, degreeTerms% "03326 1;03329 -1;08985 -1;13409 -1;10783 -2;14092 -2;11633 -1;14417 -1;13922 -1;15453 -1;14942 -2;15561 -2;15283 -1;15735 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03329 B10752.0;08985 B10752.81;10783 B10752.100;10783 B10752.101;11633 B10752.84;13409 B10752.102;14092 B10752.86;14092 B10752.87;14417 B10752.88;13922 B10752.5;14942 B10752.103;14942 B10752.104;15283 B10752.8;15453 B10752.105;15561 B10752.14;15561 B10752.15;15735 B10752.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03326 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-280069) 67108864, degreeTerms% "03326 1;03327 -1;12098 -1;13925 -1;13229 -2;14945 -2;14549 -1;15286 -1;13922 -1;15453 -1;14942 -2;15561 -2;15283 -1;15735 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03327 B10752.0;12098 B10752.1;13229 B10752.2;13229 B10752.3;14549 B10752.4;13922 B10752.5;14942 B10752.103;14942 B10752.104;15283 B10752.8;13925 B10752.9;14945 B10752.10;14945 B10752.11;15286 B10752.110;15453 B10752.105;15561 B10752.14;15561 B10752.15;15735 B10752.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08982 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-542211) 67108864, degreeTerms% "08982 1;08987 -1;17834 -1;19684 -2;21007 -1;22849 -1;26931 -2;30840 -1;23092 -1;27153 -2;31118 -1;30667 -1;36932 -2;37991 -1;32557 -1;32784 -2;33884 -1;38206 -1;38756 -2;39806 -1;38419 -1;39073 -2;39878 -1;39988 -1;40174 -2;40325 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08987 B10752.17;17834 B10752.18;19684 B10752.19;19684 B10752.20;21007 B10752.21;22849 B10752.22;26931 B10752.23;26931 B10752.24;30840 B10752.25;23092 B10752.26;27153 B10752.27;27153 B10752.28;31118 B10752.29;30667 B10752.30;36932 B10752.31;36932 B10752.32;37991 B10752.33;32557 B10752.34;32784 B10752.35;32784 B10752.36;33884 B10752.37;38206 B10752.38;38756 B10752.107;38756 B10752.108;39806 B10752.109;38419 B10752.42;39073 B10752.43;39073 B10752.44;39878 B10752.45;39988 B10752.46;40174 B10752.47;40174 B10752.48;40325 B10752.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08982 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-368599) 33554432, degreeTerms% "08982 1;08986 -1;18572 -1;19684 -1;20389 -1;21007 -1;26470 -1;26931 -1;28962 -1;30840 -1;26797 -1;27153 -1;30951 -1;31118 -1;36830 -1;36932 -1;37939 -1;37991 -1;28719 -1;32784 -1;29948 -1;33884 -1;37135 -1;38756 -1;37515 -1;39806 -1;38982 -1;39073 -1;39841 -1;39878 -1;40069 -1;40174 -1;40249 -1;40325 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08986 B10752.50;18572 B10752.51;19684 B10752.19;20389 B10752.52;21007 B10752.21;26470 B10752.97;26931 B10752.23;28962 B10752.54;30840 B10752.25;26797 B10752.55;27153 B10752.27;30951 B10752.56;31118 B10752.29;36830 B10752.98;36932 B10752.31;37939 B10752.58;37991 B10752.33;28719 B10752.59;32784 B10752.35;29948 B10752.60;33884 B10752.37;37135 B10752.61;38756 B10752.107;37515 B10752.62;39806 B10752.109;38982 B10752.63;39073 B10752.43;39841 B10752.64;39878 B10752.45;40069 B10752.65;40174 B10752.47;40249 B10752.66;40325 B10752.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-368599) 33554432, degreeTerms% "08982 1;08986 -1;18572 -1;19684 -1;20389 -1;21007 -1;26470 -1;26931 -1;28962 -1;30840 -1;26797 -1;27153 -1;30951 -1;31118 -1;36830 -1;36932 -1;37939 -1;37991 -1;28719 -1;32784 -1;29948 -1;33884 -1;37135 -1;38756 -1;37515 -1;39806 -1;38982 -1;39073 -1;39841 -1;39878 -1;40069 -1;40174 -1;40249 -1;40325 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08982 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-137045) 16777216, degreeTerms% "08982 1;08985 -1;22503 -1;22849 -1;26470 -2;26931 -2;28962 -1;30840 -1;30331 -1;30667 -1;36830 -2;36932 -2;37939 -1;37991 -1;37012 -1;38206 -1;37135 -2;38756 -2;37515 -1;39806 -1;39927 -1;39988 -1;40069 -2;40174 -2;40249 -1;40325 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08985 B10752.17;22503 B10752.67;22849 B10752.22;26470 B10752.97;26931 B10752.23;26470 B10752.126;26931 B10752.24;28962 B10752.54;30840 B10752.25;30331 B10752.69;30667 B10752.30;36830 B10752.98;36932 B10752.31;36830 B10752.127;36932 B10752.32;37939 B10752.58;37991 B10752.33;37012 B10752.71;38206 B10752.38;37135 B10752.61;38756 B10752.107;37135 B10752.72;38756 B10752.108;37515 B10752.62;39806 B10752.109;39927 B10752.73;39988 B10752.46;40069 B10752.65;40174 B10752.47;40069 B10752.74;40174 B10752.48;40249 B10752.66;40325 B10752.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08982 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-334367) 67108864, degreeTerms% "08982 1;08984 -1;22592 -1;23092 -1;26797 -2;27153 -2;30951 -1;31118 -1;30331 -1;30667 -1;36830 -2;36932 -2;37939 -1;37991 -1;38368 -1;38419 -1;38982 -2;39073 -2;39841 -1;39878 -1;39927 -1;39988 -1;40069 -2;40174 -2;40249 -1;40325 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08984 B10752.17;22592 B10752.75;23092 B10752.26;26797 B10752.55;27153 B10752.27;26797 B10752.76;27153 B10752.28;30951 B10752.56;31118 B10752.29;30331 B10752.69;30667 B10752.30;36830 B10752.98;36932 B10752.31;36830 B10752.127;36932 B10752.32;37939 B10752.58;37991 B10752.33;38368 B10752.77;38419 B10752.42;38982 B10752.63;39073 B10752.43;38982 B10752.78;39073 B10752.44;39841 B10752.64;39878 B10752.45;39927 B10752.73;39988 B10752.46;40069 B10752.65;40174 B10752.47;40069 B10752.74;40174 B10752.48;40249 B10752.66;40325 B10752.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08982 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-56495) 33554432, degreeTerms% "08982 1;08983 -1;28107 -1;32557 -1;28719 -2;32784 -2;29948 -1;33884 -1;37012 -1;38206 -1;37135 -2;38756 -2;37515 -1;39806 -1;38368 -1;38419 -1;38982 -2;39073 -2;39841 -1;39878 -1;39927 -1;39988 -1;40069 -2;40174 -2;40249 -1;40325 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08983 B10752.17;28107 B10752.79;32557 B10752.34;28719 B10752.59;32784 B10752.35;28719 B10752.80;32784 B10752.36;29948 B10752.60;33884 B10752.37;37012 B10752.71;38206 B10752.38;37135 B10752.61;38756 B10752.107;37135 B10752.72;38756 B10752.108;37515 B10752.62;39806 B10752.109;38368 B10752.77;38419 B10752.42;38982 B10752.63;39073 B10752.43;38982 B10752.78;39073 B10752.44;39841 B10752.64;39878 B10752.45;39927 B10752.73;39988 B10752.46;40069 B10752.65;40174 B10752.47;40069 B10752.74;40174 B10752.48;40249 B10752.66;40325 B10752.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03446 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (33521) 33554432, degreeTerms% "03446 1;03448 -1;08994 -1;10816 -1;10908 -1;11722 -1;13399 -1;14153 -1;14264 -1;14456 -1;13932 -1;15038 -1;15112 -1;15398 -1;15432 -1;15605 -1;15672 -1;15775 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03448 B10752.0;08994 B10752.96;10816 B10752.91;10908 B10752.95;11722 B10752.92;13399 B10752.85;14153 B10752.86;14264 B10752.87;14456 B10752.88;13932 B10752.9;15038 B10752.93;15112 B10752.11;15398 B10752.12;15432 B10752.13;15605 B10752.14;15672 B10752.15;15775 B10752.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03446 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-49461) 33554432, degreeTerms% "03446 1;03460 -1;06906 -1;10816 -1;08193 -1;11722 -1;10769 -1;14153 -1;11676 -1;14456 -1;13283 -1;15038 -1;14582 -1;15398 -1;14928 -1;15605 -1;15346 -1;15775 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03460 B10752.0;06906 B10752.89;08193 B10752.90;10769 B10752.82;11676 B10752.84;10816 B10752.91;11722 B10752.92;14153 B10752.86;14456 B10752.88;13283 B10752.2;14582 B10752.4;14928 B10752.6;15346 B10752.8;15038 B10752.93;15398 B10752.12;15605 B10752.14;15775 B10752.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03446 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-237879) 67108864, degreeTerms% "03446 1;03455 -1;06989 -1;10908 -1;08193 -1;11722 -1;10880 -1;14264 -1;11676 -1;14456 -1;13378 -1;15112 -1;14582 -1;15398 -1;15058 -1;15672 -1;15346 -1;15775 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03455 B10752.0;06989 B10752.94;08193 B10752.90;10880 B10752.83;11676 B10752.84;10908 B10752.95;11722 B10752.92;14264 B10752.87;14456 B10752.88;13378 B10752.3;14582 B10752.4;15058 B10752.7;15346 B10752.8;15112 B10752.11;15398 B10752.12;15672 B10752.15;15775 B10752.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03446 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (65083) 67108864, degreeTerms% "03446 1;03451 -1;08924 -1;13399 -1;10769 -1;14153 -1;10880 -1;14264 -1;11676 -1;14456 -1;13841 -1;15432 -1;14928 -1;15605 -1;15058 -1;15672 -1;15346 -1;15775 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03451 B10752.0;08924 B10752.81;10769 B10752.82;10880 B10752.83;11676 B10752.84;13399 B10752.85;14153 B10752.86;14264 B10752.87;14456 B10752.88;13841 B10752.5;14928 B10752.6;15058 B10752.7;15346 B10752.8;15432 B10752.13;15605 B10752.14;15672 B10752.15;15775 B10752.16"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03446 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-35379) 67108864, degreeTerms% "03446 1;03447 -1;12127 -1;13932 -1;13283 -1;15038 -1;13378 -1;15112 -1;14582 -1;15398 -1;13841 -1;15432 -1;14928 -1;15605 -1;15058 -1;15672 -1;15346 -1;15775 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03447 B10752.0;12127 B10752.1;13283 B10752.2;13378 B10752.3;14582 B10752.4;13841 B10752.5;14928 B10752.6;15058 B10752.7;15346 B10752.8;13932 B10752.9;15038 B10752.93;15112 B10752.11;15398 B10752.12;15432 B10752.13;15605 B10752.14;15672 B10752.15;15775 B10752.16"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10848
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10864

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08988 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-493825) 33554432, degreeTerms% "08988 1;08994 -1;17835 -1;19685 -1;19688 -1;21008 -1;22847 -1;26932 -1;26935 -1;30841 -1;23093 -1;27156 -1;27158 -1;31121 -1;30663 -1;36933 -1;36935 -1;37992 -1;32573 -1;32814 -1;32835 -1;33914 -1;38207 -1;38780 -1;38782 -1;39819 -1;38421 -1;39075 -1;39077 -1;39880 -1;39989 -1;40175 -1;40177 -1;40326 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08994 B10752.17;17835 B10752.18;19685 B10752.19;19688 B10752.20;21008 B10752.21;22847 B10752.22;26932 B10752.23;26935 B10752.24;30841 B10752.25;23093 B10752.26;27156 B10752.27;27158 B10752.28;31121 B10752.29;30663 B10752.30;36933 B10752.31;36935 B10752.32;37992 B10752.33;32573 B10752.34;32814 B10752.35;32835 B10752.36;33914 B10752.37;38207 B10752.38;38780 B10752.107;38782 B10752.40;39819 B10752.109;38421 B10752.42;39075 B10752.43;39077 B10752.44;39880 B10752.45;39989 B10752.46;40175 B10752.47;40177 B10752.48;40326 B10752.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08988 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-842901) 67108864, degreeTerms% "08988 1;08993 -1;18580 -1;19685 -1;20403 -1;21008 -1;26469 -1;26932 -1;28982 -1;30841 -1;26798 -1;27156 -1;30953 -1;31121 -1;36828 -1;36933 -1;37941 -1;37992 -1;28738 -1;32814 -1;29975 -1;33914 -1;37165 -1;38780 -1;37533 -1;39819 -1;38984 -1;39075 -1;39843 -1;39880 -1;40070 -1;40175 -1;40250 -1;40326 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08993 B10752.17;18580 B10752.51;19685 B10752.19;20403 B10752.52;21008 B10752.21;26469 B10752.97;26932 B10752.23;28982 B10752.54;30841 B10752.25;26798 B10752.55;27156 B10752.27;30953 B10752.56;31121 B10752.29;36828 B10752.98;36933 B10752.31;37941 B10752.58;37992 B10752.33;28738 B10752.59;32814 B10752.35;29975 B10752.60;33914 B10752.37;37165 B10752.61;38780 B10752.107;37533 B10752.62;39819 B10752.109;38984 B10752.63;39075 B10752.43;39843 B10752.64;39880 B10752.45;40070 B10752.65;40175 B10752.47;40250 B10752.66;40326 B10752.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08988 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-623127) 67108864, degreeTerms% "08988 1;08992 -1;18604 -1;19688 -1;20403 -1;21008 -1;26473 -1;26935 -1;28982 -1;30841 -1;26802 -1;27158 -1;30953 -1;31121 -1;36832 -1;36935 -1;37941 -1;37992 -1;28764 -1;32835 -1;29975 -1;33914 -1;37186 -1;38782 -1;37533 -1;39819 -1;38986 -1;39077 -1;39843 -1;39880 -1;40072 -1;40177 -1;40250 -1;40326 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08992 B10752.17;18604 B10752.99;19688 B10752.20;20403 B10752.52;21008 B10752.21;26473 B10752.126;26935 B10752.24;28982 B10752.54;30841 B10752.25;26802 B10752.76;27158 B10752.28;30953 B10752.56;31121 B10752.29;36832 B10752.127;36935 B10752.32;37941 B10752.58;37992 B10752.33;28764 B10752.80;32835 B10752.36;29975 B10752.60;33914 B10752.37;37186 B10752.72;38782 B10752.40;37533 B10752.62;39819 B10752.109;38986 B10752.78;39077 B10752.44;39843 B10752.64;39880 B10752.45;40072 B10752.74;40177 B10752.48;40250 B10752.66;40326 B10752.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08988 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-139413) 16777216, degreeTerms% "08988 1;08991 -1;22501 -1;22847 -1;26469 -1;26932 -1;26473 -1;26935 -1;28982 -1;30841 -1;30327 -1;30663 -1;36828 -1;36933 -1;36832 -1;36935 -1;37941 -1;37992 -1;37021 -1;38207 -1;37165 -1;38780 -1;37186 -1;38782 -1;37533 -1;39819 -1;39928 -1;39989 -1;40070 -1;40175 -1;40072 -1;40177 -1;40250 -1;40326 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08991 B10752.17;22501 B10752.128;22847 B10752.22;26469 B10752.97;26932 B10752.23;26473 B10752.126;26935 B10752.24;28982 B10752.54;30841 B10752.25;30327 B10752.69;30663 B10752.30;36828 B10752.98;36933 B10752.31;36832 B10752.127;36935 B10752.32;37941 B10752.58;37992 B10752.33;37021 B10752.129;38207 B10752.38;37165 B10752.61;38780 B10752.107;37186 B10752.72;38782 B10752.40;37533 B10752.62;39819 B10752.109;39928 B10752.73;39989 B10752.46;40070 B10752.65;40175 B10752.47;40072 B10752.74;40177 B10752.48;40250 B10752.66;40326 B10752.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08988 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1852271) 67108864, degreeTerms% "08988 1;08990 -1;22593 -1;23093 -1;26798 -1;27156 -1;26802 -1;27158 -1;30953 -1;31121 -1;30327 -1;30663 -1;36828 -1;36933 -1;36832 -1;36935 -1;37941 -1;37992 -1;38370 -1;38421 -1;38984 -1;39075 -1;38986 -1;39077 -1;39843 -1;39880 -1;39928 -1;39989 -1;40070 -1;40175 -1;40072 -1;40177 -1;40250 -1;40326 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08990 B10752.17;22593 B10752.75;23093 B10752.26;26798 B10752.55;27156 B10752.27;26802 B10752.76;27158 B10752.28;30953 B10752.56;31121 B10752.29;30327 B10752.69;30663 B10752.30;36828 B10752.98;36933 B10752.31;36832 B10752.127;36935 B10752.32;37941 B10752.58;37992 B10752.33;38370 B10752.77;38421 B10752.42;38984 B10752.63;39075 B10752.43;38986 B10752.78;39077 B10752.44;39843 B10752.64;39880 B10752.45;39928 B10752.73;39989 B10752.46;40070 B10752.65;40175 B10752.47;40072 B10752.74;40177 B10752.48;40250 B10752.66;40326 B10752.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08988 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-867171) 67108864, degreeTerms% "08988 1;08989 -1;28123 -1;32573 -1;28738 -1;32814 -1;28764 -1;32835 -1;29975 -1;33914 -1;37021 -1;38207 -1;37165 -1;38780 -1;37186 -1;38782 -1;37533 -1;39819 -1;38370 -1;38421 -1;38984 -1;39075 -1;38986 -1;39077 -1;39843 -1;39880 -1;39928 -1;39989 -1;40070 -1;40175 -1;40072 -1;40177 -1;40250 -1;40326 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08989 B10752.17;28123 B10752.79;32573 B10752.34;28738 B10752.59;32814 B10752.35;28764 B10752.80;32835 B10752.36;29975 B10752.60;33914 B10752.37;37021 B10752.129;38207 B10752.38;37165 B10752.61;38780 B10752.107;37186 B10752.72;38782 B10752.40;37533 B10752.62;39819 B10752.109;38370 B10752.77;38421 B10752.42;38984 B10752.63;39075 B10752.43;38986 B10752.78;39077 B10752.44;39843 B10752.64;39880 B10752.45;39928 B10752.73;39989 B10752.46;40070 B10752.65;40175 B10752.47;40072 B10752.74;40177 B10752.48;40250 B10752.66;40326 B10752.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03495 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4929823) 67108864, degreeTerms% "03495 1;03497 -1;09001 -1;10849 -1;10915 -1;11747 -1;13415 -1;14231 -1;14291 -1;14478 -1;13913 -1;14993 -1;15092 -1;15392 -1;15445 -1;15629 -1;15690 -1;15791 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03497 B10752.0;09001 B10752.96;10849 B10752.91;10915 B10752.113;11747 B10752.92;13415 B10752.85;14231 B10752.86;14291 B10752.87;14478 B10752.88;13913 B10752.9;14993 B10752.93;15092 B10752.11;15392 B10752.110;15445 B10752.13;15629 B10752.14;15690 B10752.15;15791 B10752.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03495 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-75681) 33554432, degreeTerms% "03495 1;03505 -1;06938 -1;10849 -1;08220 -1;11747 -1;10847 -1;14231 -1;11746 -1;14478 -1;13185 -1;14993 -1;14589 -1;15392 -1;14989 -1;15629 -1;15389 -1;15791 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03505 B10752.0;06938 B10752.89;08220 B10752.90;10847 B10752.82;11746 B10752.84;10849 B10752.91;11747 B10752.92;14231 B10752.86;14478 B10752.88;13185 B10752.2;14589 B10752.111;14989 B10752.6;15389 B10752.8;14993 B10752.93;15392 B10752.110;15629 B10752.14;15791 B10752.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03495 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-336833) 33554432, degreeTerms% "03495 1;03501 -1;07002 -1;10915 -1;08220 -1;11747 -1;10913 -1;14291 -1;11746 -1;14478 -1;13340 -1;15092 -1;14589 -1;15392 -1;15089 -1;15690 -1;15389 -1;15791 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03501 B10752.0;07002 B10752.94;08220 B10752.90;10913 B10752.83;11746 B10752.84;10915 B10752.113;11747 B10752.92;14291 B10752.87;14478 B10752.88;13340 B10752.3;14589 B10752.111;15089 B10752.104;15389 B10752.8;15092 B10752.11;15392 B10752.110;15690 B10752.15;15791 B10752.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03495 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-753187) 8388608, degreeTerms% "03495 1;03498 -1;08998 -1;13415 -1;10847 -1;14231 -1;10913 -1;14291 -1;11746 -1;14478 -1;13909 -1;15445 -1;14989 -1;15629 -1;15089 -1;15690 -1;15389 -1;15791 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03498 B10752.0;08998 B10752.81;10847 B10752.82;10913 B10752.83;11746 B10752.84;13415 B10752.85;14231 B10752.86;14291 B10752.87;14478 B10752.88;13909 B10752.5;14989 B10752.6;15089 B10752.104;15389 B10752.8;15445 B10752.13;15629 B10752.14;15690 B10752.15;15791 B10752.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03495 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-442845) 67108864, degreeTerms% "03495 1;03496 -1;12058 -1;13913 -1;13185 -1;14993 -1;13340 -1;15092 -1;14589 -1;15392 -1;13909 -1;15445 -1;14989 -1;15629 -1;15089 -1;15690 -1;15389 -1;15791 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03496 B10752.0;12058 B10752.1;13185 B10752.2;13340 B10752.3;14589 B10752.111;13909 B10752.5;14989 B10752.6;15089 B10752.104;15389 B10752.8;13913 B10752.9;14993 B10752.93;15092 B10752.11;15392 B10752.110;15445 B10752.13;15629 B10752.14;15690 B10752.15;15791 B10752.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08995 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1458083) 67108864, degreeTerms% "08995 1;09001 -1;17836 -1;19686 -1;19689 -1;21010 -1;22850 -1;26934 -1;26936 -1;30843 -1;23090 -1;27154 -1;27157 -1;31120 -1;30665 -1;36934 -1;36936 -1;37993 -1;32578 -1;32822 -1;32840 -1;33920 -1;38208 -1;38781 -1;38783 -1;39820 -1;38420 -1;39074 -1;39076 -1;39879 -1;39990 -1;40176 -1;40178 -1;40327 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09001 B10752.17;17836 B10752.18;19686 B10752.19;19689 B10752.20;21010 B10752.21;22850 B10752.22;26934 B10752.23;26936 B10752.24;30843 B10752.25;23090 B10752.26;27154 B10752.27;27157 B10752.28;31120 B10752.29;30665 B10752.30;36934 B10752.31;36936 B10752.32;37993 B10752.33;32578 B10752.34;32822 B10752.35;32840 B10752.36;33920 B10752.37;38208 B10752.38;38781 B10752.39;38783 B10752.40;39820 B10752.41;38420 B10752.42;39074 B10752.43;39076 B10752.44;39879 B10752.45;39990 B10752.46;40176 B10752.47;40178 B10752.48;40327 B10752.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08995 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2854745) 67108864, degreeTerms% "08995 1;09000 -1;18587 -1;19686 -1;20409 -1;21010 -1;26471 -1;26934 -1;28994 -1;30843 -1;26796 -1;27154 -1;30952 -1;31120 -1;36829 -1;36934 -1;37942 -1;37993 -1;28753 -1;32822 -1;29980 -1;33920 -1;37173 -1;38781 -1;37537 -1;39820 -1;38983 -1;39074 -1;39842 -1;39879 -1;40071 -1;40176 -1;40251 -1;40327 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09000 B10752.17;18587 B10752.51;19686 B10752.19;20409 B10752.52;21010 B10752.21;26471 B10752.97;26934 B10752.23;28994 B10752.54;30843 B10752.25;26796 B10752.55;27154 B10752.27;30952 B10752.56;31120 B10752.29;36829 B10752.98;36934 B10752.31;37942 B10752.58;37993 B10752.33;28753 B10752.59;32822 B10752.35;29980 B10752.60;33920 B10752.37;37173 B10752.61;38781 B10752.39;37537 B10752.62;39820 B10752.41;38983 B10752.63;39074 B10752.43;39842 B10752.64;39879 B10752.45;40071 B10752.65;40176 B10752.47;40251 B10752.66;40327 B10752.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08995 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-879149) 33554432, degreeTerms% "08995 1;08999 -1;18605 -1;19689 -1;20409 -1;21010 -1;26475 -1;26936 -1;28994 -1;30843 -1;26800 -1;27157 -1;30952 -1;31120 -1;36834 -1;36936 -1;37942 -1;37993 -1;28768 -1;32840 -1;29980 -1;33920 -1;37191 -1;38783 -1;37537 -1;39820 -1;38985 -1;39076 -1;39842 -1;39879 -1;40073 -1;40178 -1;40251 -1;40327 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08999 B10752.17;18605 B10752.99;19689 B10752.20;20409 B10752.52;21010 B10752.21;26475 B10752.126;26936 B10752.24;28994 B10752.54;30843 B10752.25;26800 B10752.76;27157 B10752.28;30952 B10752.56;31120 B10752.29;36834 B10752.127;36936 B10752.32;37942 B10752.58;37993 B10752.33;28768 B10752.80;32840 B10752.36;29980 B10752.60;33920 B10752.37;37191 B10752.72;38783 B10752.40;37537 B10752.62;39820 B10752.41;38985 B10752.78;39076 B10752.44;39842 B10752.64;39879 B10752.45;40073 B10752.74;40178 B10752.48;40251 B10752.66;40327 B10752.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08995 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-318939) 33554432, degreeTerms% "08995 1;08998 -1;22504 -1;22850 -1;26471 -1;26934 -1;26475 -1;26936 -1;28994 -1;30843 -1;30329 -1;30665 -1;36829 -1;36934 -1;36834 -1;36936 -1;37942 -1;37993 -1;37027 -1;38208 -1;37173 -1;38781 -1;37191 -1;38783 -1;37537 -1;39820 -1;39929 -1;39990 -1;40071 -1;40176 -1;40073 -1;40178 -1;40251 -1;40327 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08998 B10752.17;22504 B10752.67;22850 B10752.22;26471 B10752.97;26934 B10752.23;26475 B10752.126;26936 B10752.24;28994 B10752.54;30843 B10752.25;30329 B10752.69;30665 B10752.30;36829 B10752.98;36934 B10752.31;36834 B10752.127;36936 B10752.32;37942 B10752.58;37993 B10752.33;37027 B10752.71;38208 B10752.38;37173 B10752.61;38781 B10752.39;37191 B10752.72;38783 B10752.40;37537 B10752.62;39820 B10752.41;39929 B10752.73;39990 B10752.46;40071 B10752.65;40176 B10752.47;40073 B10752.74;40178 B10752.48;40251 B10752.66;40327 B10752.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08995 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1372693) 67108864, degreeTerms% "08995 1;08997 -1;22590 -1;23090 -1;26796 -1;27154 -1;26800 -1;27157 -1;30952 -1;31120 -1;30329 -1;30665 -1;36829 -1;36934 -1;36834 -1;36936 -1;37942 -1;37993 -1;38369 -1;38420 -1;38983 -1;39074 -1;38985 -1;39076 -1;39842 -1;39879 -1;39929 -1;39990 -1;40071 -1;40176 -1;40073 -1;40178 -1;40251 -1;40327 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08997 B10752.17;22590 B10752.75;23090 B10752.26;26796 B10752.55;27154 B10752.27;26800 B10752.76;27157 B10752.28;30952 B10752.56;31120 B10752.29;30329 B10752.69;30665 B10752.30;36829 B10752.98;36934 B10752.31;36834 B10752.127;36936 B10752.32;37942 B10752.58;37993 B10752.33;38369 B10752.77;38420 B10752.42;38983 B10752.63;39074 B10752.43;38985 B10752.78;39076 B10752.44;39842 B10752.64;39879 B10752.45;39929 B10752.73;39990 B10752.46;40071 B10752.65;40176 B10752.47;40073 B10752.74;40178 B10752.48;40251 B10752.66;40327 B10752.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10864
end
