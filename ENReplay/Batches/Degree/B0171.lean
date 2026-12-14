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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows10944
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P021

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows10944

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09048 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-267999) 33554432, degreeTerms% "09048 1;09053 -1;18576 -1;19711 -1;20399 -1;21018 -1;26481 -1;26962 -1;28976 -1;30854 -1;26824 -1;27186 -1;30971 -1;31146 -1;36842 -1;36951 -1;37966 -1;38004 -1;28730 -1;32807 -1;29970 -1;33908 -1;37160 -1;38776 -1;37529 -1;39815 -1;39026 -1;39117 -1;39851 -1;39888 -1;40085 -1;40190 -1;40259 -1;40335 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09053 B10944.0;18576 B10944.1;19711 B10944.2;20399 B10944.3;21018 B10944.4;26481 B10944.5;26962 B10944.6;28976 B10944.7;30854 B10944.8;26824 B10944.9;27186 B10944.10;30971 B10944.11;31146 B10944.12;36842 B10944.13;36951 B10944.14;37966 B10944.15;38004 B10944.16;28730 B10944.17;32807 B10944.18;29970 B10944.19;33908 B10944.20;37160 B10944.21;38776 B10944.22;37529 B10944.23;39815 B10944.24;39026 B10944.25;39117 B10944.26;39851 B10944.27;39888 B10944.28;40085 B10944.29;40190 B10944.30;40259 B10944.31;40335 B10944.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09048 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-537225) 67108864, degreeTerms% "09048 1;09052 -1;18609 -1;19723 -1;20399 -1;21018 -1;26493 -1;26977 -1;28976 -1;30854 -1;26838 -1;27193 -1;30971 -1;31146 -1;36856 -1;36958 -1;37966 -1;38004 -1;28760 -1;32831 -1;29970 -1;33908 -1;37184 -1;38790 -1;37529 -1;39815 -1;39031 -1;39122 -1;39851 -1;39888 -1;40092 -1;40197 -1;40259 -1;40335 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09052 B10944.0;18609 B10944.33;19723 B10944.34;20399 B10944.3;21018 B10944.4;26493 B10944.35;26977 B10944.36;28976 B10944.7;30854 B10944.8;26838 B10944.37;27193 B10944.38;30971 B10944.11;31146 B10944.12;36856 B10944.39;36958 B10944.40;37966 B10944.15;38004 B10944.16;28760 B10944.41;32831 B10944.42;29970 B10944.19;33908 B10944.20;37184 B10944.43;38790 B10944.44;37529 B10944.23;39815 B10944.24;39031 B10944.45;39122 B10944.46;39851 B10944.27;39888 B10944.28;40092 B10944.47;40197 B10944.48;40259 B10944.31;40335 B10944.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09048 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-910159) 67108864, degreeTerms% "09048 1;09051 -1;22505 -1;22872 -1;26481 -1;26962 -1;26493 -1;26977 -1;28976 -1;30854 -1;30348 -1;30692 -1;36842 -1;36951 -1;36856 -1;36958 -1;37966 -1;38004 -1;37015 -1;38227 -1;37160 -1;38776 -1;37184 -1;38790 -1;37529 -1;39815 -1;39937 -1;39998 -1;40085 -1;40190 -1;40092 -1;40197 -1;40259 -1;40335 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09051 B10944.0;22505 B10944.49;22872 B10944.50;26481 B10944.5;26962 B10944.6;26493 B10944.35;26977 B10944.36;28976 B10944.7;30854 B10944.8;30348 B10944.51;30692 B10944.52;36842 B10944.13;36951 B10944.14;36856 B10944.39;36958 B10944.40;37966 B10944.15;38004 B10944.16;37015 B10944.53;38227 B10944.54;37160 B10944.21;38776 B10944.22;37184 B10944.43;38790 B10944.44;37529 B10944.23;39815 B10944.24;39937 B10944.55;39998 B10944.56;40085 B10944.29;40190 B10944.30;40092 B10944.47;40197 B10944.48;40259 B10944.31;40335 B10944.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09048 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-541323) 67108864, degreeTerms% "09048 1;09050 -1;22610 -1;23116 -1;26824 -1;27186 -1;26838 -1;27193 -1;30971 -1;31146 -1;30348 -1;30692 -1;36842 -1;36951 -1;36856 -1;36958 -1;37966 -1;38004 -1;38393 -1;38444 -1;39026 -1;39117 -1;39031 -1;39122 -1;39851 -1;39888 -1;39937 -1;39998 -1;40085 -1;40190 -1;40092 -1;40197 -1;40259 -1;40335 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09050 B10944.0;22610 B10944.57;23116 B10944.58;26824 B10944.9;27186 B10944.10;26838 B10944.37;27193 B10944.38;30971 B10944.11;31146 B10944.12;30348 B10944.51;30692 B10944.52;36842 B10944.13;36951 B10944.14;36856 B10944.39;36958 B10944.40;37966 B10944.15;38004 B10944.16;38393 B10944.59;38444 B10944.60;39026 B10944.25;39117 B10944.26;39031 B10944.45;39122 B10944.46;39851 B10944.27;39888 B10944.28;39937 B10944.55;39998 B10944.56;40085 B10944.29;40190 B10944.30;40092 B10944.47;40197 B10944.48;40259 B10944.31;40335 B10944.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09048 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1266195) 67108864, degreeTerms% "09048 1;09049 -1;28117 -1;32568 -1;28730 -1;32807 -1;28760 -1;32831 -1;29970 -1;33908 -1;37015 -1;38227 -1;37160 -1;38776 -1;37184 -1;38790 -1;37529 -1;39815 -1;38393 -1;38444 -1;39026 -1;39117 -1;39031 -1;39122 -1;39851 -1;39888 -1;39937 -1;39998 -1;40085 -1;40190 -1;40092 -1;40197 -1;40259 -1;40335 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09049 B10944.0;28117 B10944.61;32568 B10944.62;28730 B10944.17;32807 B10944.18;28760 B10944.41;32831 B10944.42;29970 B10944.19;33908 B10944.20;37015 B10944.53;38227 B10944.54;37160 B10944.21;38776 B10944.22;37184 B10944.43;38790 B10944.44;37529 B10944.23;39815 B10944.24;38393 B10944.59;38444 B10944.60;39026 B10944.25;39117 B10944.26;39031 B10944.45;39122 B10944.46;39851 B10944.27;39888 B10944.28;39937 B10944.55;39998 B10944.56;40085 B10944.29;40190 B10944.30;40092 B10944.47;40197 B10944.48;40259 B10944.31;40335 B10944.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03375 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-113607) 4194304, degreeTerms% "03375 1;03377 -1;09061 -1;10804 -1;10902 -1;11697 -1;13429 -1;14125 -1;14257 -1;14433 -1;13998 -1;14972 -1;15080 -1;15368 -1;15466 -1;15578 -1;15647 -1;15751 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03377 B10944.63;09061 B10944.64;10804 B10944.65;10902 B10944.66;11697 B10944.67;13429 B10944.68;14125 B10944.69;14257 B10944.70;14433 B10944.71;13998 B10944.72;14972 B10944.73;15080 B10944.74;15368 B10944.75;15466 B10944.76;15578 B10944.77;15647 B10944.78;15751 B10944.79"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03375 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-699261) 67108864, degreeTerms% "03375 1;03389 -1;06871 -1;10804 -1;08171 -1;11697 -1;10748 -1;14125 -1;11651 -1;14433 -1;13153 -1;14972 -1;14559 -1;15368 -1;14893 -1;15578 -1;15301 -1;15751 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03389 B10944.63;06871 B10944.80;08171 B10944.81;10748 B10944.82;11651 B10944.83;10804 B10944.65;11697 B10944.67;14125 B10944.69;14433 B10944.71;13153 B10944.84;14559 B10944.85;14893 B10944.86;15301 B10944.87;14972 B10944.73;15368 B10944.75;15578 B10944.77;15751 B10944.79"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03375 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-338049) 8388608, degreeTerms% "03375 1;03384 -1;06982 -1;10902 -1;08171 -1;11697 -1;10887 -1;14257 -1;11651 -1;14433 -1;13333 -1;15080 -1;14559 -1;15368 -1;15051 -1;15647 -1;15301 -1;15751 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03384 B10944.63;06982 B10944.88;08171 B10944.81;10887 B10944.89;11651 B10944.83;10902 B10944.66;11697 B10944.67;14257 B10944.70;14433 B10944.71;13333 B10944.90;14559 B10944.85;15051 B10944.91;15301 B10944.87;15080 B10944.74;15368 B10944.75;15647 B10944.78;15751 B10944.79"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03375 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-934787) 67108864, degreeTerms% "03375 1;03380 -1;08952 -1;13429 -1;10748 -1;14125 -1;10887 -1;14257 -1;11651 -1;14433 -1;13855 -1;15466 -1;14893 -1;15578 -1;15051 -1;15647 -1;15301 -1;15751 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03380 B10944.63;08952 B10944.92;10748 B10944.82;10887 B10944.89;11651 B10944.83;13429 B10944.68;14125 B10944.69;14257 B10944.70;14433 B10944.71;13855 B10944.93;14893 B10944.86;15051 B10944.91;15301 B10944.87;15466 B10944.76;15578 B10944.77;15647 B10944.78;15751 B10944.79"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03375 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-308287) 16777216, degreeTerms% "03375 1;03376 -1;12044 -1;13998 -1;13153 -1;14972 -1;13333 -1;15080 -1;14559 -1;15368 -1;13855 -1;15466 -1;14893 -1;15578 -1;15051 -1;15647 -1;15301 -1;15751 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03376 B10944.63;12044 B10944.94;13153 B10944.84;13333 B10944.90;14559 B10944.85;13855 B10944.93;14893 B10944.86;15051 B10944.91;15301 B10944.87;13998 B10944.72;14972 B10944.73;15080 B10944.74;15368 B10944.75;15466 B10944.76;15578 B10944.77;15647 B10944.78;15751 B10944.79"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09055 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-641465) 67108864, degreeTerms% "09055 1;09061 -1;17846 -1;19712 -1;19724 -1;21020 -1;22876 -1;26964 -1;26978 -1;30856 -1;23109 -1;27177 -1;27191 -1;31142 -1;30695 -1;36952 -1;36959 -1;38005 -1;32569 -1;32808 -1;32832 -1;33909 -1;38228 -1;38777 -1;38791 -1;39816 -1;38441 -1;39114 -1;39121 -1;39889 -1;39999 -1;40191 -1;40198 -1;40336 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09061 B10944.0;17846 B10944.95;19712 B10944.2;19724 B10944.34;21020 B10944.4;22876 B10944.50;26964 B10944.6;26978 B10944.36;30856 B10944.8;23109 B10944.58;27177 B10944.10;27191 B10944.38;31142 B10944.12;30695 B10944.52;36952 B10944.14;36959 B10944.40;38005 B10944.16;32569 B10944.62;32808 B10944.18;32832 B10944.42;33909 B10944.20;38228 B10944.54;38777 B10944.22;38791 B10944.44;39816 B10944.24;38441 B10944.60;39114 B10944.26;39121 B10944.46;39889 B10944.96;39999 B10944.56;40191 B10944.30;40198 B10944.48;40336 B10944.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09055 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-172367) 67108864, degreeTerms% "09055 1;09060 -1;18577 -1;19712 -1;20400 -1;21020 -1;26483 -1;26964 -1;28978 -1;30856 -1;26813 -1;27177 -1;30966 -1;31142 -1;36843 -1;36952 -1;37967 -1;38005 -1;28732 -1;32808 -1;29971 -1;33909 -1;37161 -1;38777 -1;37530 -1;39816 -1;39023 -1;39114 -1;39852 -1;39889 -1;40086 -1;40191 -1;40260 -1;40336 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09060 B10944.0;18577 B10944.1;19712 B10944.2;20400 B10944.3;21020 B10944.4;26483 B10944.5;26964 B10944.6;28978 B10944.7;30856 B10944.8;26813 B10944.9;27177 B10944.10;30966 B10944.11;31142 B10944.12;36843 B10944.13;36952 B10944.14;37967 B10944.15;38005 B10944.16;28732 B10944.17;32808 B10944.18;29971 B10944.19;33909 B10944.20;37161 B10944.21;38777 B10944.22;37530 B10944.23;39816 B10944.24;39023 B10944.25;39114 B10944.26;39852 B10944.97;39889 B10944.96;40086 B10944.29;40191 B10944.30;40260 B10944.31;40336 B10944.32"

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

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09055 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-258567) 67108864, degreeTerms% "09055 1;09059 -1;18610 -1;19724 -1;20400 -1;21020 -1;26494 -1;26978 -1;28978 -1;30856 -1;26835 -1;27191 -1;30966 -1;31142 -1;36857 -1;36959 -1;37967 -1;38005 -1;28761 -1;32832 -1;29971 -1;33909 -1;37185 -1;38791 -1;37530 -1;39816 -1;39030 -1;39121 -1;39852 -1;39889 -1;40093 -1;40198 -1;40260 -1;40336 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09059 B10944.0;18610 B10944.33;19724 B10944.34;20400 B10944.3;21020 B10944.4;26494 B10944.35;26978 B10944.36;28978 B10944.7;30856 B10944.8;26835 B10944.37;27191 B10944.38;30966 B10944.11;31142 B10944.12;36857 B10944.39;36959 B10944.40;37967 B10944.15;38005 B10944.16;28761 B10944.41;32832 B10944.42;29971 B10944.19;33909 B10944.20;37185 B10944.43;38791 B10944.44;37530 B10944.23;39816 B10944.24;39030 B10944.45;39121 B10944.46;39852 B10944.97;39889 B10944.96;40093 B10944.47;40198 B10944.48;40260 B10944.31;40336 B10944.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09055 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-102307) 67108864, degreeTerms% "09055 1;09058 -1;22512 -1;22876 -1;26483 -1;26964 -1;26494 -1;26978 -1;28978 -1;30856 -1;30351 -1;30695 -1;36843 -1;36952 -1;36857 -1;36959 -1;37967 -1;38005 -1;37017 -1;38228 -1;37161 -1;38777 -1;37185 -1;38791 -1;37530 -1;39816 -1;39938 -1;39999 -1;40086 -1;40191 -1;40093 -1;40198 -1;40260 -1;40336 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09058 B10944.0;22512 B10944.49;22876 B10944.50;26483 B10944.5;26964 B10944.6;26494 B10944.35;26978 B10944.36;28978 B10944.7;30856 B10944.8;30351 B10944.51;30695 B10944.52;36843 B10944.13;36952 B10944.14;36857 B10944.39;36959 B10944.40;37967 B10944.15;38005 B10944.16;37017 B10944.53;38228 B10944.54;37161 B10944.21;38777 B10944.22;37185 B10944.43;38791 B10944.44;37530 B10944.23;39816 B10944.24;39938 B10944.55;39999 B10944.56;40086 B10944.29;40191 B10944.30;40093 B10944.47;40198 B10944.48;40260 B10944.31;40336 B10944.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09055 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-296687) 67108864, degreeTerms% "09055 1;09057 -1;22603 -1;23109 -1;26813 -1;27177 -1;26835 -1;27191 -1;30966 -1;31142 -1;30351 -1;30695 -1;36843 -1;36952 -1;36857 -1;36959 -1;37967 -1;38005 -1;38390 -1;38441 -1;39023 -1;39114 -1;39030 -1;39121 -1;39852 -1;39889 -1;39938 -1;39999 -1;40086 -1;40191 -1;40093 -1;40198 -1;40260 -1;40336 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09057 B10944.0;22603 B10944.57;23109 B10944.58;26813 B10944.9;27177 B10944.10;26835 B10944.37;27191 B10944.38;30966 B10944.11;31142 B10944.12;30351 B10944.51;30695 B10944.52;36843 B10944.13;36952 B10944.14;36857 B10944.39;36959 B10944.40;37967 B10944.15;38005 B10944.16;38390 B10944.59;38441 B10944.60;39023 B10944.25;39114 B10944.26;39030 B10944.45;39121 B10944.46;39852 B10944.97;39889 B10944.96;39938 B10944.55;39999 B10944.56;40086 B10944.29;40191 B10944.30;40093 B10944.47;40198 B10944.48;40260 B10944.31;40336 B10944.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09055 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-568861) 33554432, degreeTerms% "09055 1;09056 -1;28118 -1;32569 -1;28732 -1;32808 -1;28761 -1;32832 -1;29971 -1;33909 -1;37017 -1;38228 -1;37161 -1;38777 -1;37185 -1;38791 -1;37530 -1;39816 -1;38390 -1;38441 -1;39023 -1;39114 -1;39030 -1;39121 -1;39852 -1;39889 -1;39938 -1;39999 -1;40086 -1;40191 -1;40093 -1;40198 -1;40260 -1;40336 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09056 B10944.0;28118 B10944.61;32569 B10944.62;28732 B10944.17;32808 B10944.18;28761 B10944.41;32832 B10944.42;29971 B10944.19;33909 B10944.20;37017 B10944.53;38228 B10944.54;37161 B10944.21;38777 B10944.22;37185 B10944.43;38791 B10944.44;37530 B10944.23;39816 B10944.24;38390 B10944.59;38441 B10944.60;39023 B10944.25;39114 B10944.26;39030 B10944.45;39121 B10944.46;39852 B10944.97;39889 B10944.96;39938 B10944.55;39999 B10944.56;40086 B10944.29;40191 B10944.30;40093 B10944.47;40198 B10944.48;40260 B10944.31;40336 B10944.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10944
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10960

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03396 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1518851) 67108864, degreeTerms% "03396 1;03398 -1;09067 -1;10815 -2;11704 -1;13424 -1;14132 -2;14439 -1;14050 -1;15037 -2;15374 -1;15462 -1;15584 -2;15757 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03398 B10944.63;09067 B10944.64;10815 B10944.98;10815 B10944.66;11704 B10944.67;13424 B10944.99;14132 B10944.69;14132 B10944.70;14439 B10944.71;14050 B10944.72;15037 B10944.100;15037 B10944.74;15374 B10944.75;15462 B10944.101;15584 B10944.77;15584 B10944.78;15757 B10944.79"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03396 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-87473) 67108864, degreeTerms% "03396 1;03405 -1;06885 -1;10815 -1;08177 -1;11704 -1;10762 -1;14132 -1;11657 -1;14439 -1;13269 -1;15037 -1;14569 -1;15374 -1;14914 -1;15584 -1;15315 -1;15757 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03405 B10944.102;06885 B10944.80;08177 B10944.81;10762 B10944.82;11657 B10944.83;10815 B10944.98;11704 B10944.67;14132 B10944.69;14439 B10944.71;13269 B10944.84;14569 B10944.85;14914 B10944.86;15315 B10944.87;15037 B10944.100;15374 B10944.75;15584 B10944.77;15757 B10944.79"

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

noncomputable def row2 : WeightedRow := ⟨mkRat (-87473) 67108864, degreeTerms% "03396 1;03405 -1;06885 -1;10815 -1;08177 -1;11704 -1;10762 -1;14132 -1;11657 -1;14439 -1;13269 -1;15037 -1;14569 -1;15374 -1;14914 -1;15584 -1;15315 -1;15757 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03396 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-58015) 4194304, degreeTerms% "03396 1;03401 -1;08918 -1;13424 -1;10762 -2;14132 -2;11657 -1;14439 -1;13835 -1;15462 -1;14914 -2;15584 -2;15315 -1;15757 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03401 B10944.63;08918 B10944.92;10762 B10944.82;10762 B10944.103;11657 B10944.83;13424 B10944.99;14132 B10944.69;14132 B10944.70;14439 B10944.71;13835 B10944.93;14914 B10944.86;14914 B10944.104;15315 B10944.87;15462 B10944.101;15584 B10944.77;15584 B10944.78;15757 B10944.79"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03396 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (251853) 33554432, degreeTerms% "03396 1;03397 -1;12116 -1;14050 -1;13269 -2;15037 -2;14569 -1;15374 -1;13835 -1;15462 -1;14914 -2;15584 -2;15315 -1;15757 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03397 B10944.63;12116 B10944.94;13269 B10944.84;13269 B10944.90;14569 B10944.85;13835 B10944.93;14914 B10944.86;14914 B10944.104;15315 B10944.87;14050 B10944.72;15037 B10944.100;15037 B10944.74;15374 B10944.75;15462 B10944.101;15584 B10944.77;15584 B10944.78;15757 B10944.79"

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
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09062 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-66443) 2097152, degreeTerms% "09062 1;09067 -1;17847 -1;19714 -2;21021 -1;22873 -1;26965 -2;30857 -1;23117 -1;27188 -2;31147 -1;30693 -1;36953 -2;38006 -1;32570 -1;32810 -2;33910 -1;38229 -1;38778 -2;39817 -1;38445 -1;39119 -2;39890 -1;40000 -1;40192 -2;40337 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09067 B10944.0;17847 B10944.95;19714 B10944.2;19714 B10944.34;21021 B10944.4;22873 B10944.50;26965 B10944.6;26965 B10944.36;30857 B10944.8;23117 B10944.58;27188 B10944.10;27188 B10944.38;31147 B10944.12;30693 B10944.52;36953 B10944.14;36953 B10944.40;38006 B10944.16;32570 B10944.62;32810 B10944.18;32810 B10944.42;33910 B10944.20;38229 B10944.54;38778 B10944.22;38778 B10944.44;39817 B10944.24;38445 B10944.60;39119 B10944.26;39119 B10944.46;39890 B10944.28;40000 B10944.56;40192 B10944.30;40192 B10944.48;40337 B10944.32"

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
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09062 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-905481) 67108864, degreeTerms% "09062 1;09066 -1;18582 -1;19714 -1;20401 -1;21021 -1;26485 -1;26965 -1;28979 -1;30857 -1;26828 -1;27188 -1;30972 -1;31147 -1;36846 -1;36953 -1;37968 -1;38006 -1;28734 -1;32810 -1;29972 -1;33910 -1;37163 -1;38778 -1;37531 -1;39817 -1;39028 -1;39119 -1;39853 -1;39890 -1;40087 -1;40192 -1;40261 -1;40337 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09066 B10944.105;18582 B10944.1;19714 B10944.2;20401 B10944.3;21021 B10944.4;26485 B10944.5;26965 B10944.6;28979 B10944.7;30857 B10944.8;26828 B10944.9;27188 B10944.10;30972 B10944.11;31147 B10944.12;36846 B10944.13;36953 B10944.14;37968 B10944.15;38006 B10944.16;28734 B10944.17;32810 B10944.18;29972 B10944.19;33910 B10944.20;37163 B10944.21;38778 B10944.22;37531 B10944.23;39817 B10944.24;39028 B10944.25;39119 B10944.26;39853 B10944.27;39890 B10944.28;40087 B10944.29;40192 B10944.30;40261 B10944.31;40337 B10944.32"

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

noncomputable def row7 : WeightedRow := ⟨mkRat (-905481) 67108864, degreeTerms% "09062 1;09066 -1;18582 -1;19714 -1;20401 -1;21021 -1;26485 -1;26965 -1;28979 -1;30857 -1;26828 -1;27188 -1;30972 -1;31147 -1;36846 -1;36953 -1;37968 -1;38006 -1;28734 -1;32810 -1;29972 -1;33910 -1;37163 -1;38778 -1;37531 -1;39817 -1;39028 -1;39119 -1;39853 -1;39890 -1;40087 -1;40192 -1;40261 -1;40337 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09062 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (94629) 67108864, degreeTerms% "09062 1;09065 -1;22506 -1;22873 -1;26485 -2;26965 -2;28979 -1;30857 -1;30349 -1;30693 -1;36846 -2;36953 -2;37968 -1;38006 -1;37018 -1;38229 -1;37163 -2;38778 -2;37531 -1;39817 -1;39939 -1;40000 -1;40087 -2;40192 -2;40261 -1;40337 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09065 B10944.0;22506 B10944.49;22873 B10944.50;26485 B10944.5;26965 B10944.6;26485 B10944.106;26965 B10944.36;28979 B10944.7;30857 B10944.8;30349 B10944.51;30693 B10944.52;36846 B10944.13;36953 B10944.14;36846 B10944.107;36953 B10944.40;37968 B10944.15;38006 B10944.16;37018 B10944.53;38229 B10944.54;37163 B10944.21;38778 B10944.22;37163 B10944.43;38778 B10944.44;37531 B10944.23;39817 B10944.24;39939 B10944.55;40000 B10944.56;40087 B10944.29;40192 B10944.30;40087 B10944.47;40192 B10944.48;40261 B10944.31;40337 B10944.32"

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
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09062 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-28377) 2097152, degreeTerms% "09062 1;09064 -1;22611 -1;23117 -1;26828 -2;27188 -2;30972 -1;31147 -1;30349 -1;30693 -1;36846 -2;36953 -2;37968 -1;38006 -1;38394 -1;38445 -1;39028 -2;39119 -2;39853 -1;39890 -1;39939 -1;40000 -1;40087 -2;40192 -2;40261 -1;40337 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09064 B10944.0;22611 B10944.57;23117 B10944.58;26828 B10944.9;27188 B10944.10;26828 B10944.37;27188 B10944.38;30972 B10944.11;31147 B10944.12;30349 B10944.51;30693 B10944.52;36846 B10944.13;36953 B10944.14;36846 B10944.107;36953 B10944.40;37968 B10944.15;38006 B10944.16;38394 B10944.59;38445 B10944.60;39028 B10944.25;39119 B10944.26;39028 B10944.45;39119 B10944.46;39853 B10944.27;39890 B10944.28;39939 B10944.55;40000 B10944.56;40087 B10944.29;40192 B10944.30;40087 B10944.47;40192 B10944.48;40261 B10944.31;40337 B10944.32"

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
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09062 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-735567) 33554432, degreeTerms% "09062 1;09063 -1;28119 -1;32570 -1;28734 -2;32810 -2;29972 -1;33910 -1;37018 -1;38229 -1;37163 -2;38778 -2;37531 -1;39817 -1;38394 -1;38445 -1;39028 -2;39119 -2;39853 -1;39890 -1;39939 -1;40000 -1;40087 -2;40192 -2;40261 -1;40337 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09063 B10944.0;28119 B10944.61;32570 B10944.62;28734 B10944.17;32810 B10944.18;28734 B10944.41;32810 B10944.42;29972 B10944.19;33910 B10944.20;37018 B10944.53;38229 B10944.54;37163 B10944.21;38778 B10944.22;37163 B10944.43;38778 B10944.44;37531 B10944.23;39817 B10944.24;38394 B10944.59;38445 B10944.60;39028 B10944.25;39119 B10944.26;39028 B10944.45;39119 B10944.46;39853 B10944.27;39890 B10944.28;39939 B10944.55;40000 B10944.56;40087 B10944.29;40192 B10944.30;40087 B10944.47;40192 B10944.48;40261 B10944.31;40337 B10944.32"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03425 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3963317) 67108864, degreeTerms% "03425 1;03427 -1;09074 -1;10822 -1;10863 -1;11715 -1;13439 -1;14146 -1;14218 -1;14449 -1;14005 -1;15030 -1;15007 -1;15379 -1;15476 -1;15598 -1;15616 -1;15768 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03427 B10944.63;09074 B10944.64;10822 B10944.98;10863 B10944.108;11715 B10944.67;13439 B10944.68;14146 B10944.69;14218 B10944.70;14449 B10944.71;14005 B10944.109;15030 B10944.100;15007 B10944.110;15379 B10944.75;15476 B10944.76;15598 B10944.77;15616 B10944.78;15768 B10944.79"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03425 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (261845) 33554432, degreeTerms% "03425 1;03439 -1;06899 -1;10822 -1;08187 -1;11715 -1;10790 -1;14146 -1;11669 -1;14449 -1;13255 -1;15030 -1;14574 -1;15379 -1;14935 -1;15598 -1;15325 -1;15768 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03439 B10944.63;06899 B10944.80;08187 B10944.81;10790 B10944.82;11669 B10944.83;10822 B10944.98;11715 B10944.67;14146 B10944.69;14449 B10944.71;13255 B10944.84;14574 B10944.85;14935 B10944.86;15325 B10944.87;15030 B10944.100;15379 B10944.75;15598 B10944.77;15768 B10944.79"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03425 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-411051) 67108864, degreeTerms% "03425 1;03434 -1;06925 -1;10863 -1;08187 -1;11715 -1;10840 -1;14218 -1;11669 -1;14449 -1;13178 -1;15007 -1;14574 -1;15379 -1;14975 -1;15616 -1;15325 -1;15768 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03434 B10944.63;06925 B10944.88;08187 B10944.81;10840 B10944.103;11669 B10944.83;10863 B10944.108;11715 B10944.67;14218 B10944.70;14449 B10944.71;13178 B10944.90;14574 B10944.85;14975 B10944.104;15325 B10944.87;15007 B10944.110;15379 B10944.75;15616 B10944.78;15768 B10944.79"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03425 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-208673) 67108864, degreeTerms% "03425 1;03430 -1;08966 -1;13439 -1;10790 -1;14146 -1;10840 -1;14218 -1;11669 -1;14449 -1;13862 -1;15476 -1;14935 -1;15598 -1;14975 -1;15616 -1;15325 -1;15768 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03430 B10944.63;08966 B10944.92;10790 B10944.82;10840 B10944.103;11669 B10944.83;13439 B10944.68;14146 B10944.69;14218 B10944.70;14449 B10944.71;13862 B10944.93;14935 B10944.86;14975 B10944.104;15325 B10944.87;15476 B10944.76;15598 B10944.77;15616 B10944.78;15768 B10944.79"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03425 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1231387) 33554432, degreeTerms% "03425 1;03426 -1;12051 -1;14005 -1;13255 -1;15030 -1;13178 -1;15007 -1;14574 -1;15379 -1;13862 -1;15476 -1;14935 -1;15598 -1;14975 -1;15616 -1;15325 -1;15768 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03426 B10944.63;12051 B10944.111;13255 B10944.84;13178 B10944.90;14574 B10944.85;13862 B10944.93;14935 B10944.86;14975 B10944.104;15325 B10944.87;14005 B10944.109;15030 B10944.100;15007 B10944.110;15379 B10944.75;15476 B10944.76;15598 B10944.77;15616 B10944.78;15768 B10944.79"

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

end EN.Certificate.ReplayDegreeRows.Rows10960
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10976

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09068 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-200039) 33554432, degreeTerms% "09068 1;09074 -1;17848 -1;19715 -1;19718 -1;21023 -1;22877 -1;26966 -1;26974 -1;30859 -1;23110 -1;27187 -1;27179 -1;31144 -1;30696 -1;36954 -1;36956 -1;38007 -1;32571 -1;32811 -1;32818 -1;33911 -1;38230 -1;38779 -1;38785 -1;39818 -1;38443 -1;39118 -1;39116 -1;39891 -1;40001 -1;40193 -1;40195 -1;40338 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09074 B10944.0;17848 B10944.95;19715 B10944.2;19718 B10944.34;21023 B10944.4;22877 B10944.50;26966 B10944.6;26974 B10944.36;30859 B10944.8;23110 B10944.112;27187 B10944.10;27179 B10944.38;31144 B10944.113;30696 B10944.52;36954 B10944.14;36956 B10944.40;38007 B10944.16;32571 B10944.62;32811 B10944.18;32818 B10944.42;33911 B10944.20;38230 B10944.54;38779 B10944.22;38785 B10944.44;39818 B10944.24;38443 B10944.114;39118 B10944.26;39116 B10944.46;39891 B10944.115;40001 B10944.56;40193 B10944.30;40195 B10944.48;40338 B10944.32"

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
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09068 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-88783) 8388608, degreeTerms% "09068 1;09073 -1;18583 -1;19715 -1;20402 -1;21023 -1;26487 -1;26966 -1;28981 -1;30859 -1;26826 -1;27187 -1;30969 -1;31144 -1;36848 -1;36954 -1;37969 -1;38007 -1;28735 -1;32811 -1;29973 -1;33911 -1;37164 -1;38779 -1;37532 -1;39818 -1;39027 -1;39118 -1;39854 -1;39891 -1;40088 -1;40193 -1;40262 -1;40338 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09073 B10944.0;18583 B10944.1;19715 B10944.2;20402 B10944.3;21023 B10944.4;26487 B10944.5;26966 B10944.6;28981 B10944.7;30859 B10944.8;26826 B10944.9;27187 B10944.10;30969 B10944.116;31144 B10944.113;36848 B10944.13;36954 B10944.14;37969 B10944.15;38007 B10944.16;28735 B10944.17;32811 B10944.18;29973 B10944.19;33911 B10944.20;37164 B10944.21;38779 B10944.22;37532 B10944.23;39818 B10944.24;39027 B10944.25;39118 B10944.26;39854 B10944.117;39891 B10944.115;40088 B10944.29;40193 B10944.30;40262 B10944.31;40338 B10944.32"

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
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09068 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-682599) 67108864, degreeTerms% "09068 1;09072 -1;18589 -1;19718 -1;20402 -1;21023 -1;26490 -1;26974 -1;28981 -1;30859 -1;26817 -1;27179 -1;30969 -1;31144 -1;36852 -1;36956 -1;37969 -1;38007 -1;28749 -1;32818 -1;29973 -1;33911 -1;37171 -1;38785 -1;37532 -1;39818 -1;39025 -1;39116 -1;39854 -1;39891 -1;40090 -1;40195 -1;40262 -1;40338 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09072 B10944.0;18589 B10944.33;19718 B10944.34;20402 B10944.3;21023 B10944.4;26490 B10944.106;26974 B10944.36;28981 B10944.7;30859 B10944.8;26817 B10944.37;27179 B10944.38;30969 B10944.116;31144 B10944.113;36852 B10944.107;36956 B10944.40;37969 B10944.15;38007 B10944.16;28749 B10944.41;32818 B10944.42;29973 B10944.19;33911 B10944.20;37171 B10944.43;38785 B10944.44;37532 B10944.23;39818 B10944.24;39025 B10944.45;39116 B10944.46;39854 B10944.117;39891 B10944.115;40090 B10944.47;40195 B10944.48;40262 B10944.31;40338 B10944.32"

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
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09068 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-748139) 67108864, degreeTerms% "09068 1;09071 -1;22513 -1;22877 -1;26487 -1;26966 -1;26490 -1;26974 -1;28981 -1;30859 -1;30352 -1;30696 -1;36848 -1;36954 -1;36852 -1;36956 -1;37969 -1;38007 -1;37020 -1;38230 -1;37164 -1;38779 -1;37171 -1;38785 -1;37532 -1;39818 -1;39940 -1;40001 -1;40088 -1;40193 -1;40090 -1;40195 -1;40262 -1;40338 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09071 B10944.0;22513 B10944.49;22877 B10944.50;26487 B10944.5;26966 B10944.6;26490 B10944.106;26974 B10944.36;28981 B10944.7;30859 B10944.8;30352 B10944.51;30696 B10944.52;36848 B10944.13;36954 B10944.14;36852 B10944.107;36956 B10944.40;37969 B10944.15;38007 B10944.16;37020 B10944.53;38230 B10944.54;37164 B10944.21;38779 B10944.22;37171 B10944.43;38785 B10944.44;37532 B10944.23;39818 B10944.24;39940 B10944.55;40001 B10944.56;40088 B10944.29;40193 B10944.30;40090 B10944.47;40195 B10944.48;40262 B10944.31;40338 B10944.32"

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
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09068 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-40685) 8388608, degreeTerms% "09068 1;09070 -1;22604 -1;23110 -1;26826 -1;27187 -1;26817 -1;27179 -1;30969 -1;31144 -1;30352 -1;30696 -1;36848 -1;36954 -1;36852 -1;36956 -1;37969 -1;38007 -1;38392 -1;38443 -1;39027 -1;39118 -1;39025 -1;39116 -1;39854 -1;39891 -1;39940 -1;40001 -1;40088 -1;40193 -1;40090 -1;40195 -1;40262 -1;40338 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09070 B10944.0;22604 B10944.118;23110 B10944.112;26826 B10944.9;27187 B10944.10;26817 B10944.37;27179 B10944.38;30969 B10944.116;31144 B10944.113;30352 B10944.51;30696 B10944.52;36848 B10944.13;36954 B10944.14;36852 B10944.107;36956 B10944.40;37969 B10944.15;38007 B10944.16;38392 B10944.119;38443 B10944.114;39027 B10944.25;39118 B10944.26;39025 B10944.45;39116 B10944.46;39854 B10944.117;39891 B10944.115;39940 B10944.55;40001 B10944.56;40088 B10944.29;40193 B10944.30;40090 B10944.47;40195 B10944.48;40262 B10944.31;40338 B10944.32"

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
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09068 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3622569) 67108864, degreeTerms% "09068 1;09069 -1;28120 -1;32571 -1;28735 -1;32811 -1;28749 -1;32818 -1;29973 -1;33911 -1;37020 -1;38230 -1;37164 -1;38779 -1;37171 -1;38785 -1;37532 -1;39818 -1;38392 -1;38443 -1;39027 -1;39118 -1;39025 -1;39116 -1;39854 -1;39891 -1;39940 -1;40001 -1;40088 -1;40193 -1;40090 -1;40195 -1;40262 -1;40338 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09069 B10944.0;28120 B10944.61;32571 B10944.62;28735 B10944.17;32811 B10944.18;28749 B10944.41;32818 B10944.42;29973 B10944.19;33911 B10944.20;37020 B10944.53;38230 B10944.54;37164 B10944.21;38779 B10944.22;37171 B10944.43;38785 B10944.44;37532 B10944.23;39818 B10944.24;38392 B10944.119;38443 B10944.114;39027 B10944.25;39118 B10944.26;39025 B10944.45;39116 B10944.46;39854 B10944.117;39891 B10944.115;39940 B10944.55;40001 B10944.56;40088 B10944.29;40193 B10944.30;40090 B10944.47;40195 B10944.48;40262 B10944.31;40338 B10944.32"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03467 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-247355) 33554432, degreeTerms% "03467 1;03469 -1;09081 -1;10830 -1;10921 -1;11735 -1;13446 -1;14212 -1;14285 -1;14468 -1;13971 -1;14960 -1;15073 -1;15363 -1;15487 -1;15611 -1;15679 -1;15781 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03469 B10944.63;09081 B10944.64;10830 B10944.65;10921 B10944.66;11735 B10944.67;13446 B10944.68;14212 B10944.69;14285 B10944.70;14468 B10944.71;13971 B10944.72;14960 B10944.73;15073 B10944.74;15363 B10944.120;15487 B10944.76;15611 B10944.77;15679 B10944.78;15781 B10944.79"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03467 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-143557) 33554432, degreeTerms% "03467 1;03477 -1;06913 -1;10830 -1;08200 -1;11735 -1;10828 -1;14212 -1;11734 -1;14468 -1;13141 -1;14960 -1;14554 -1;15363 -1;14956 -1;15611 -1;15360 -1;15781 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03477 B10944.63;06913 B10944.80;08200 B10944.81;10828 B10944.82;11734 B10944.83;10830 B10944.65;11735 B10944.67;14212 B10944.69;14468 B10944.71;13141 B10944.84;14554 B10944.121;14956 B10944.86;15360 B10944.87;14960 B10944.73;15363 B10944.120;15611 B10944.77;15781 B10944.79"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03467 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-110235) 33554432, degreeTerms% "03467 1;03473 -1;06996 -1;10921 -1;08200 -1;11735 -1;10920 -1;14285 -1;11734 -1;14468 -1;13321 -1;15073 -1;14554 -1;15363 -1;15070 -1;15679 -1;15360 -1;15781 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03473 B10944.63;06996 B10944.88;08200 B10944.81;10920 B10944.89;11734 B10944.83;10921 B10944.66;11735 B10944.67;14285 B10944.70;14468 B10944.71;13321 B10944.90;14554 B10944.121;15070 B10944.91;15360 B10944.87;15073 B10944.74;15363 B10944.120;15679 B10944.78;15781 B10944.79"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03467 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-70829) 16777216, degreeTerms% "03467 1;03470 -1;09078 -1;13446 -1;10828 -1;14212 -1;10920 -1;14285 -1;11734 -1;14468 -1;13967 -1;15487 -1;14956 -1;15611 -1;15070 -1;15679 -1;15360 -1;15781 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03470 B10944.63;09078 B10944.92;10828 B10944.82;10920 B10944.89;11734 B10944.83;13446 B10944.68;14212 B10944.69;14285 B10944.70;14468 B10944.71;13967 B10944.93;14956 B10944.86;15070 B10944.91;15360 B10944.87;15487 B10944.76;15611 B10944.77;15679 B10944.78;15781 B10944.79"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03467 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-477293) 67108864, degreeTerms% "03467 1;03468 -1;12021 -1;13971 -1;13141 -1;14960 -1;13321 -1;15073 -1;14554 -1;15363 -1;13967 -1;15487 -1;14956 -1;15611 -1;15070 -1;15679 -1;15360 -1;15781 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03468 B10944.63;12021 B10944.94;13141 B10944.84;13321 B10944.90;14554 B10944.121;13967 B10944.93;14956 B10944.86;15070 B10944.91;15360 B10944.87;13971 B10944.72;14960 B10944.73;15073 B10944.74;15363 B10944.120;15487 B10944.76;15611 B10944.77;15679 B10944.78;15781 B10944.79"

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
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09075 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-110733) 16777216, degreeTerms% "09075 1;09081 -1;17849 -1;19716 -1;19725 -1;21024 -1;22883 -1;26973 -1;26980 -1;30861 -1;23105 -1;27175 -1;27190 -1;31141 -1;30703 -1;36955 -1;36962 -1;38008 -1;32575 -1;32816 -1;32837 -1;33916 -1;38231 -1;38784 -1;38794 -1;39821 -1;38440 -1;39113 -1;39120 -1;39888 -1;40002 -1;40194 -1;40199 -1;40339 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09081 B10944.0;17849 B10944.95;19716 B10944.2;19725 B10944.34;21024 B10944.4;22883 B10944.50;26973 B10944.6;26980 B10944.36;30861 B10944.8;23105 B10944.58;27175 B10944.10;27190 B10944.38;31141 B10944.12;30703 B10944.52;36955 B10944.14;36962 B10944.40;38008 B10944.16;32575 B10944.62;32816 B10944.18;32837 B10944.42;33916 B10944.20;38231 B10944.54;38784 B10944.22;38794 B10944.44;39821 B10944.24;38440 B10944.60;39113 B10944.26;39120 B10944.46;39888 B10944.96;40002 B10944.56;40194 B10944.30;40199 B10944.48;40339 B10944.32"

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
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09075 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-213619) 33554432, degreeTerms% "09075 1;09080 -1;18584 -1;19716 -1;20405 -1;21024 -1;26488 -1;26973 -1;28992 -1;30861 -1;26811 -1;27175 -1;30964 -1;31141 -1;36850 -1;36955 -1;37972 -1;38008 -1;28747 -1;32816 -1;29977 -1;33916 -1;37169 -1;38784 -1;37535 -1;39821 -1;39022 -1;39113 -1;39851 -1;39888 -1;40089 -1;40194 -1;40263 -1;40339 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09080 B10944.0;18584 B10944.1;19716 B10944.2;20405 B10944.3;21024 B10944.4;26488 B10944.5;26973 B10944.6;28992 B10944.7;30861 B10944.8;26811 B10944.9;27175 B10944.10;30964 B10944.11;31141 B10944.12;36850 B10944.13;36955 B10944.14;37972 B10944.15;38008 B10944.16;28747 B10944.17;32816 B10944.18;29977 B10944.19;33916 B10944.20;37169 B10944.21;38784 B10944.22;37535 B10944.23;39821 B10944.24;39022 B10944.25;39113 B10944.26;39851 B10944.97;39888 B10944.96;40089 B10944.29;40194 B10944.30;40263 B10944.31;40339 B10944.32"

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
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09075 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-127011) 67108864, degreeTerms% "09075 1;09079 -1;18611 -1;19725 -1;20405 -1;21024 -1;26495 -1;26980 -1;28992 -1;30861 -1;26833 -1;27190 -1;30964 -1;31141 -1;36859 -1;36962 -1;37972 -1;38008 -1;28765 -1;32837 -1;29977 -1;33916 -1;37190 -1;38794 -1;37535 -1;39821 -1;39029 -1;39120 -1;39851 -1;39888 -1;40094 -1;40199 -1;40263 -1;40339 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09079 B10944.0;18611 B10944.33;19725 B10944.34;20405 B10944.3;21024 B10944.4;26495 B10944.35;26980 B10944.36;28992 B10944.7;30861 B10944.8;26833 B10944.37;27190 B10944.38;30964 B10944.11;31141 B10944.12;36859 B10944.39;36962 B10944.40;37972 B10944.15;38008 B10944.16;28765 B10944.41;32837 B10944.42;29977 B10944.19;33916 B10944.20;37190 B10944.43;38794 B10944.44;37535 B10944.23;39821 B10944.24;39029 B10944.45;39120 B10944.46;39851 B10944.97;39888 B10944.96;40094 B10944.47;40199 B10944.48;40263 B10944.31;40339 B10944.32"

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
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09075 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-108525) 67108864, degreeTerms% "09075 1;09078 -1;22520 -1;22883 -1;26488 -1;26973 -1;26495 -1;26980 -1;28992 -1;30861 -1;30359 -1;30703 -1;36850 -1;36955 -1;36859 -1;36962 -1;37972 -1;38008 -1;37025 -1;38231 -1;37169 -1;38784 -1;37190 -1;38794 -1;37535 -1;39821 -1;39941 -1;40002 -1;40089 -1;40194 -1;40094 -1;40199 -1;40263 -1;40339 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09078 B10944.0;22520 B10944.122;22883 B10944.50;26488 B10944.5;26973 B10944.6;26495 B10944.35;26980 B10944.36;28992 B10944.7;30861 B10944.8;30359 B10944.51;30703 B10944.52;36850 B10944.13;36955 B10944.14;36859 B10944.39;36962 B10944.40;37972 B10944.15;38008 B10944.16;37025 B10944.123;38231 B10944.54;37169 B10944.21;38784 B10944.22;37190 B10944.43;38794 B10944.44;37535 B10944.23;39821 B10944.24;39941 B10944.55;40002 B10944.56;40089 B10944.29;40194 B10944.30;40094 B10944.47;40199 B10944.48;40263 B10944.31;40339 B10944.32"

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
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09075 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-142823) 33554432, degreeTerms% "09075 1;09077 -1;22599 -1;23105 -1;26811 -1;27175 -1;26833 -1;27190 -1;30964 -1;31141 -1;30359 -1;30703 -1;36850 -1;36955 -1;36859 -1;36962 -1;37972 -1;38008 -1;38389 -1;38440 -1;39022 -1;39113 -1;39029 -1;39120 -1;39851 -1;39888 -1;39941 -1;40002 -1;40089 -1;40194 -1;40094 -1;40199 -1;40263 -1;40339 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09077 B10944.0;22599 B10944.57;23105 B10944.58;26811 B10944.9;27175 B10944.10;26833 B10944.37;27190 B10944.38;30964 B10944.11;31141 B10944.12;30359 B10944.51;30703 B10944.52;36850 B10944.13;36955 B10944.14;36859 B10944.39;36962 B10944.40;37972 B10944.15;38008 B10944.16;38389 B10944.59;38440 B10944.60;39022 B10944.25;39113 B10944.26;39029 B10944.45;39120 B10944.46;39851 B10944.97;39888 B10944.96;39941 B10944.55;40002 B10944.56;40089 B10944.29;40194 B10944.30;40094 B10944.47;40199 B10944.48;40263 B10944.31;40339 B10944.32"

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

end EN.Certificate.ReplayDegreeRows.Rows10976
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10992

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09075 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-99321) 8388608, degreeTerms% "09075 1;09076 -1;28124 -1;32575 -1;28747 -1;32816 -1;28765 -1;32837 -1;29977 -1;33916 -1;37025 -1;38231 -1;37169 -1;38784 -1;37190 -1;38794 -1;37535 -1;39821 -1;38389 -1;38440 -1;39022 -1;39113 -1;39029 -1;39120 -1;39851 -1;39888 -1;39941 -1;40002 -1;40089 -1;40194 -1;40094 -1;40199 -1;40263 -1;40339 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09076 B10944.0;28124 B10944.61;32575 B10944.62;28747 B10944.17;32816 B10944.18;28765 B10944.41;32837 B10944.42;29977 B10944.19;33916 B10944.20;37025 B10944.123;38231 B10944.54;37169 B10944.21;38784 B10944.22;37190 B10944.43;38794 B10944.44;37535 B10944.23;39821 B10944.24;38389 B10944.59;38440 B10944.60;39022 B10944.25;39113 B10944.26;39029 B10944.45;39120 B10944.46;39851 B10944.97;39888 B10944.96;39941 B10944.55;40002 B10944.56;40089 B10944.29;40194 B10944.30;40094 B10944.47;40199 B10944.48;40263 B10944.31;40339 B10944.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03483 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-404569) 16777216, degreeTerms% "03483 1;03485 -1;09087 -1;10870 -2;11741 -1;13452 -1;14225 -2;14473 -1;13977 -1;15000 -2;15375 -1;15493 -1;15623 -2;15786 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03485 B10944.63;09087 B10944.64;10870 B10944.65;10870 B10944.108;11741 B10944.67;13452 B10944.68;14225 B10944.69;14225 B10944.70;14473 B10944.71;13977 B10944.72;15000 B10944.73;15000 B10944.110;15375 B10944.120;15493 B10944.76;15623 B10944.77;15623 B10944.78;15786 B10944.79"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03483 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1054531) 67108864, degreeTerms% "03483 1;03489 -1;06932 -1;10870 -1;08211 -1;11741 -1;10868 -1;14225 -1;11740 -1;14473 -1;13166 -1;15000 -1;14570 -1;15375 -1;14996 -1;15623 -1;15372 -1;15786 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03489 B10944.102;06932 B10944.80;08211 B10944.81;10868 B10944.82;11740 B10944.83;10870 B10944.65;11741 B10944.67;14225 B10944.69;14473 B10944.71;13166 B10944.84;14570 B10944.121;14996 B10944.86;15372 B10944.87;15000 B10944.73;15375 B10944.120;15623 B10944.77;15786 B10944.79"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1054531) 67108864, degreeTerms% "03483 1;03489 -1;06932 -1;10870 -1;08211 -1;11741 -1;10868 -1;14225 -1;11740 -1;14473 -1;13166 -1;15000 -1;14570 -1;15375 -1;14996 -1;15623 -1;15372 -1;15786 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03483 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-599139) 67108864, degreeTerms% "03483 1;03486 -1;09085 -1;13452 -1;10868 -2;14225 -2;11740 -1;14473 -1;13974 -1;15493 -1;14996 -2;15623 -2;15372 -1;15786 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03486 B10944.63;09085 B10944.92;10868 B10944.82;10868 B10944.103;11740 B10944.83;13452 B10944.68;14225 B10944.69;14225 B10944.70;14473 B10944.71;13974 B10944.93;14996 B10944.86;14996 B10944.104;15372 B10944.87;15493 B10944.76;15623 B10944.77;15623 B10944.78;15786 B10944.79"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03483 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-149255) 8388608, degreeTerms% "03483 1;03484 -1;12027 -1;13977 -1;13166 -2;15000 -2;14570 -1;15375 -1;13974 -1;15493 -1;14996 -2;15623 -2;15372 -1;15786 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03484 B10944.63;12027 B10944.94;13166 B10944.84;13166 B10944.90;14570 B10944.121;13974 B10944.93;14996 B10944.86;14996 B10944.104;15372 B10944.87;13977 B10944.72;15000 B10944.73;15000 B10944.110;15375 B10944.120;15493 B10944.76;15623 B10944.77;15623 B10944.78;15786 B10944.79"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09082 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-374883) 16777216, degreeTerms% "09082 1;09087 -1;17850 -1;19719 -2;21025 -1;22884 -1;26975 -2;30862 -1;23106 -1;27178 -2;31143 -1;30704 -1;36957 -2;38009 -1;32576 -1;32819 -2;33917 -1;38232 -1;38786 -2;39822 -1;38442 -1;39115 -2;39890 -1;40003 -1;40196 -2;40340 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09087 B10944.0;17850 B10944.95;19719 B10944.2;19719 B10944.34;21025 B10944.4;22884 B10944.50;26975 B10944.6;26975 B10944.36;30862 B10944.8;23106 B10944.58;27178 B10944.10;27178 B10944.38;31143 B10944.12;30704 B10944.52;36957 B10944.14;36957 B10944.40;38009 B10944.16;32576 B10944.62;32819 B10944.18;32819 B10944.42;33917 B10944.20;38232 B10944.54;38786 B10944.22;38786 B10944.44;39822 B10944.24;38442 B10944.60;39115 B10944.26;39115 B10944.46;39890 B10944.96;40003 B10944.56;40196 B10944.30;40196 B10944.48;40340 B10944.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09082 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-357489) 33554432, degreeTerms% "09082 1;09086 -1;18590 -1;19719 -1;20407 -1;21025 -1;26492 -1;26975 -1;28993 -1;30862 -1;26815 -1;27178 -1;30967 -1;31143 -1;36854 -1;36957 -1;37973 -1;38009 -1;28750 -1;32819 -1;29978 -1;33917 -1;37172 -1;38786 -1;37536 -1;39822 -1;39024 -1;39115 -1;39853 -1;39890 -1;40091 -1;40196 -1;40264 -1;40340 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09086 B10944.105;18590 B10944.1;19719 B10944.2;20407 B10944.3;21025 B10944.4;26492 B10944.5;26975 B10944.6;28993 B10944.7;30862 B10944.8;26815 B10944.9;27178 B10944.10;30967 B10944.11;31143 B10944.12;36854 B10944.13;36957 B10944.14;37973 B10944.15;38009 B10944.16;28750 B10944.17;32819 B10944.18;29978 B10944.19;33917 B10944.20;37172 B10944.21;38786 B10944.22;37536 B10944.23;39822 B10944.24;39024 B10944.25;39115 B10944.26;39853 B10944.97;39890 B10944.96;40091 B10944.29;40196 B10944.30;40264 B10944.31;40340 B10944.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-357489) 33554432, degreeTerms% "09082 1;09086 -1;18590 -1;19719 -1;20407 -1;21025 -1;26492 -1;26975 -1;28993 -1;30862 -1;26815 -1;27178 -1;30967 -1;31143 -1;36854 -1;36957 -1;37973 -1;38009 -1;28750 -1;32819 -1;29978 -1;33917 -1;37172 -1;38786 -1;37536 -1;39822 -1;39024 -1;39115 -1;39853 -1;39890 -1;40091 -1;40196 -1;40264 -1;40340 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09082 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-102849) 8388608, degreeTerms% "09082 1;09085 -1;22521 -1;22884 -1;26492 -2;26975 -2;28993 -1;30862 -1;30360 -1;30704 -1;36854 -2;36957 -2;37973 -1;38009 -1;37026 -1;38232 -1;37172 -2;38786 -2;37536 -1;39822 -1;39942 -1;40003 -1;40091 -2;40196 -2;40264 -1;40340 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09085 B10944.0;22521 B10944.122;22884 B10944.50;26492 B10944.5;26975 B10944.6;26492 B10944.106;26975 B10944.36;28993 B10944.7;30862 B10944.8;30360 B10944.51;30704 B10944.52;36854 B10944.13;36957 B10944.14;36854 B10944.107;36957 B10944.40;37973 B10944.15;38009 B10944.16;37026 B10944.123;38232 B10944.54;37172 B10944.21;38786 B10944.22;37172 B10944.43;38786 B10944.44;37536 B10944.23;39822 B10944.24;39942 B10944.55;40003 B10944.56;40091 B10944.29;40196 B10944.30;40091 B10944.47;40196 B10944.48;40264 B10944.31;40340 B10944.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09082 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (487373) 33554432, degreeTerms% "09082 1;09084 -1;22600 -1;23106 -1;26815 -2;27178 -2;30967 -1;31143 -1;30360 -1;30704 -1;36854 -2;36957 -2;37973 -1;38009 -1;38391 -1;38442 -1;39024 -2;39115 -2;39853 -1;39890 -1;39942 -1;40003 -1;40091 -2;40196 -2;40264 -1;40340 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09084 B10944.0;22600 B10944.57;23106 B10944.58;26815 B10944.9;27178 B10944.10;26815 B10944.37;27178 B10944.38;30967 B10944.11;31143 B10944.12;30360 B10944.51;30704 B10944.52;36854 B10944.13;36957 B10944.14;36854 B10944.107;36957 B10944.40;37973 B10944.15;38009 B10944.16;38391 B10944.59;38442 B10944.60;39024 B10944.25;39115 B10944.26;39024 B10944.45;39115 B10944.46;39853 B10944.97;39890 B10944.96;39942 B10944.55;40003 B10944.56;40091 B10944.29;40196 B10944.30;40091 B10944.47;40196 B10944.48;40264 B10944.31;40340 B10944.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09082 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-527107) 67108864, degreeTerms% "09082 1;09083 -1;28125 -1;32576 -1;28750 -2;32819 -2;29978 -1;33917 -1;37026 -1;38232 -1;37172 -2;38786 -2;37536 -1;39822 -1;38391 -1;38442 -1;39024 -2;39115 -2;39853 -1;39890 -1;39942 -1;40003 -1;40091 -2;40196 -2;40264 -1;40340 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09083 B10944.0;28125 B10944.61;32576 B10944.62;28750 B10944.17;32819 B10944.18;28750 B10944.41;32819 B10944.42;29978 B10944.19;33917 B10944.20;37026 B10944.123;38232 B10944.54;37172 B10944.21;38786 B10944.22;37172 B10944.43;38786 B10944.44;37536 B10944.23;39822 B10944.24;38391 B10944.59;38442 B10944.60;39024 B10944.25;39115 B10944.26;39024 B10944.45;39115 B10944.46;39853 B10944.97;39890 B10944.96;39942 B10944.55;40003 B10944.56;40091 B10944.29;40196 B10944.30;40091 B10944.47;40196 B10944.48;40264 B10944.31;40340 B10944.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03219 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-354591) 8388608, degreeTerms% "03219 1;03220 -1;09093 -1;11201 -2;11825 -1;12834 -1;14723 -2;15486 -1;12964 -1;14860 -2;15507 -1;14494 -1;15199 -2;15678 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03220 B10944.124;09093 B10944.125;12834 B10944.126;12964 B10944.127;14494 B10944.128;11201 B10944.129;14723 B10944.130;14860 B10944.131;15199 B10944.132;11201 B10944.133;14723 B10944.134;14860 B10944.135;15199 B10944.136;11825 B10944.137;15486 B10944.138;15507 B10944.139;15678 B10944.140"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03219 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-785275) 33554432, degreeTerms% "03219 1;03222 -1;08467 -1;11201 -1;11069 -1;11825 -1;10532 -1;14723 -1;13934 -1;15486 -1;10721 -1;14860 -1;14007 -1;15507 -1;11578 -1;15199 -1;14375 -1;15678 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03222 B10944.141;08467 B10944.142;10532 B10944.143;10721 B10944.144;11578 B10944.145;11069 B10944.146;13934 B10944.147;14007 B10944.148;14375 B10944.149;11201 B10944.129;14723 B10944.130;14860 B10944.131;15199 B10944.132;11825 B10944.137;15486 B10944.138;15507 B10944.139;15678 B10944.140"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-785275) 33554432, degreeTerms% "03219 1;03222 -1;08467 -1;11201 -1;11069 -1;11825 -1;10532 -1;14723 -1;13934 -1;15486 -1;10721 -1;14860 -1;14007 -1;15507 -1;11578 -1;15199 -1;14375 -1;15678 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03219 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-734199) 33554432, degreeTerms% "03219 1;03230 -1;06712 -1;12834 -1;10532 -2;14723 -2;13934 -1;15486 -1;08109 -1;14494 -1;11578 -2;15199 -2;14375 -1;15678 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03230 B10944.124;06712 B10944.150;08109 B10944.151;10532 B10944.143;11578 B10944.145;10532 B10944.152;11578 B10944.153;13934 B10944.147;14375 B10944.149;12834 B10944.126;14494 B10944.128;14723 B10944.130;15199 B10944.132;14723 B10944.134;15199 B10944.136;15486 B10944.138;15678 B10944.140"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10992
end
