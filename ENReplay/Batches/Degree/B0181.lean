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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayDegreeMaskMoves.Rows11520
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P018
public import ENReplay.Keys.P022
public import ENReplay.Keys.P026
public import ENReplay.Keys.P028
public import ENReplay.Keys.P031
public import ENReplay.Keys.P034
public import ENReplay.Keys.P036
public import ENReplay.Keys.P039
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880
public import ENReplay.Keys.P032
public import ENReplay.Keys.P035
public import ENReplay.Keys.P042
public import ENReplay.Keys.P047

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows11584

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09461 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (4281) 33554432, degreeTerms% "09461 1;09466 -1;19361 -1;19883 -1;21016 -1;21085 -1;26956 -1;27275 -1;31130 -1;31278 -1;26963 -1;27277 -1;31132 -1;31279 -1;36945 -1;37003 -1;38091 -1;38125 -1;35227 -1;35439 -1;35985 -1;36127 -1;39682 -1;39787 -1;40257 -1;40333 -1;39683 -1;39788 -1;40258 -1;40334 -1;40750 -1;40826 -1;40859 -1;40895 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09466 B11520.17;19361 B11520.51;19883 B11520.19;21016 B11520.52;21085 B11520.21;26956 B11520.53;27275 B11520.113;31130 B11520.54;31278 B11520.25;26963 B11520.55;27277 B11520.115;31132 B11520.56;31279 B11520.29;36945 B11520.57;37003 B11520.31;38091 B11520.58;38125 B11520.33;35227 B11520.59;35439 B11520.35;35985 B11520.60;36127 B11520.37;39682 B11520.61;39787 B11520.39;40257 B11520.62;40333 B11520.41;39683 B11520.63;39788 B11520.43;40258 B11520.64;40334 B11520.45;40750 B11520.65;40826 B11520.47;40859 B11520.66;40895 B11520.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09461 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-376181) 33554432, degreeTerms% "09461 1;09465 -1;19366 -1;19885 -1;21016 -1;21085 -1;26965 -1;27278 -1;31130 -1;31278 -1;26967 -1;27279 -1;31132 -1;31279 -1;36953 -1;37004 -1;38091 -1;38125 -1;35231 -1;35440 -1;35985 -1;36127 -1;39684 -1;39789 -1;40257 -1;40333 -1;39685 -1;39790 -1;40258 -1;40334 -1;40751 -1;40827 -1;40859 -1;40895 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09465 B11520.17;19366 B11520.126;19885 B11520.20;21016 B11520.52;21085 B11520.21;26965 B11520.68;27278 B11520.114;31130 B11520.54;31278 B11520.25;26967 B11520.76;27279 B11520.116;31132 B11520.56;31279 B11520.29;36953 B11520.70;37004 B11520.119;38091 B11520.58;38125 B11520.33;35231 B11520.80;35440 B11520.36;35985 B11520.60;36127 B11520.37;39684 B11520.72;39789 B11520.40;40257 B11520.62;40333 B11520.41;39685 B11520.78;39790 B11520.44;40258 B11520.64;40334 B11520.45;40751 B11520.74;40827 B11520.48;40859 B11520.66;40895 B11520.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09461 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-71507) 67108864, degreeTerms% "09461 1;09464 -1;22644 -1;23159 -1;26956 -1;27275 -1;26965 -1;27278 -1;31130 -1;31278 -1;30392 -1;30743 -1;36945 -1;37003 -1;36953 -1;37004 -1;38091 -1;38125 -1;38653 -1;38714 -1;39682 -1;39787 -1;39684 -1;39789 -1;40257 -1;40333 -1;40499 -1;40545 -1;40750 -1;40826 -1;40751 -1;40827 -1;40859 -1;40895 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09464 B11520.17;22644 B11520.67;23159 B11520.22;26956 B11520.53;27275 B11520.113;26965 B11520.68;27278 B11520.114;31130 B11520.54;31278 B11520.25;30392 B11520.69;30743 B11520.30;36945 B11520.57;37003 B11520.31;36953 B11520.70;37004 B11520.119;38091 B11520.58;38125 B11520.33;38653 B11520.71;38714 B11520.38;39682 B11520.61;39787 B11520.39;39684 B11520.72;39789 B11520.40;40257 B11520.62;40333 B11520.41;40499 B11520.73;40545 B11520.46;40750 B11520.65;40826 B11520.47;40751 B11520.74;40827 B11520.48;40859 B11520.66;40895 B11520.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09461 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-537181) 67108864, degreeTerms% "09461 1;09463 -1;22651 -1;23166 -1;26963 -1;27277 -1;26967 -1;27279 -1;31132 -1;31279 -1;30392 -1;30743 -1;36945 -1;37003 -1;36953 -1;37004 -1;38091 -1;38125 -1;38654 -1;38715 -1;39683 -1;39788 -1;39685 -1;39790 -1;40258 -1;40334 -1;40499 -1;40545 -1;40750 -1;40826 -1;40751 -1;40827 -1;40859 -1;40895 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09463 B11520.17;22651 B11520.75;23166 B11520.26;26963 B11520.55;27277 B11520.115;26967 B11520.76;27279 B11520.116;31132 B11520.56;31279 B11520.29;30392 B11520.69;30743 B11520.30;36945 B11520.57;37003 B11520.31;36953 B11520.70;37004 B11520.119;38091 B11520.58;38125 B11520.33;38654 B11520.77;38715 B11520.42;39683 B11520.63;39788 B11520.43;39685 B11520.78;39790 B11520.44;40258 B11520.64;40334 B11520.45;40499 B11520.73;40545 B11520.46;40750 B11520.65;40826 B11520.47;40751 B11520.74;40827 B11520.48;40859 B11520.66;40895 B11520.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09461 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-355961) 67108864, degreeTerms% "09461 1;09462 -1;34770 -1;34855 -1;35227 -1;35439 -1;35231 -1;35440 -1;35985 -1;36127 -1;38653 -1;38714 -1;39682 -1;39787 -1;39684 -1;39789 -1;40257 -1;40333 -1;38654 -1;38715 -1;39683 -1;39788 -1;39685 -1;39790 -1;40258 -1;40334 -1;40499 -1;40545 -1;40750 -1;40826 -1;40751 -1;40827 -1;40859 -1;40895 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09462 B11520.17;34770 B11520.79;34855 B11520.34;35227 B11520.59;35439 B11520.35;35231 B11520.80;35440 B11520.36;35985 B11520.60;36127 B11520.37;38653 B11520.71;38714 B11520.38;39682 B11520.61;39787 B11520.39;39684 B11520.72;39789 B11520.40;40257 B11520.62;40333 B11520.41;38654 B11520.77;38715 B11520.42;39683 B11520.63;39788 B11520.43;39685 B11520.78;39790 B11520.44;40258 B11520.64;40334 B11520.45;40499 B11520.73;40545 B11520.46;40750 B11520.65;40826 B11520.47;40751 B11520.74;40827 B11520.48;40859 B11520.66;40895 B11520.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03708 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-870569) 67108864, degreeTerms% "03708 1;03711 -1;09474 -1;11685 -1;11755 -1;11926 -1;14247 -1;15293 -1;15405 -1;15742 -1;14320 -1;15364 -1;15417 -1;15782 -1;15638 -1;15836 -1;15878 -1;15914 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03711 B11520.0;09474 B11520.97;11685 B11520.92;11755 B11520.83;11926 B11520.84;14247 B11520.98;15293 B11520.94;15405 B11520.121;15742 B11520.88;14320 B11520.5;15364 B11520.95;15417 B11520.7;15782 B11520.8;15638 B11520.13;15836 B11520.96;15878 B11520.91;15914 B11520.122"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03708 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-592615) 67108864, degreeTerms% "03708 1;03716 -1;09406 -1;11685 -1;11684 -1;11926 -1;14054 -1;15293 -1;15291 -1;15742 -1;14174 -1;15364 -1;15362 -1;15782 -1;15511 -1;15836 -1;15833 -1;15914 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03716 B11520.0;09406 B11520.17;11684 B11520.82;11685 B11520.92;11926 B11520.84;14054 B11520.93;15291 B11520.86;15293 B11520.94;15742 B11520.88;14174 B11520.2;15362 B11520.89;15364 B11520.95;15782 B11520.8;15511 B11520.10;15833 B11520.124;15836 B11520.96;15914 B11520.122"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03708 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-535071) 67108864, degreeTerms% "03708 1;03712 -1;09472 -1;11755 -1;11684 -1;11926 -1;14244 -1;15405 -1;15291 -1;15742 -1;14317 -1;15417 -1;15362 -1;15782 -1;15634 -1;15878 -1;15833 -1;15914 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03712 B11520.0;09472 B11520.81;11684 B11520.82;11755 B11520.83;11926 B11520.84;14244 B11520.85;15291 B11520.86;15405 B11520.121;15742 B11520.88;14317 B11520.3;15362 B11520.89;15417 B11520.7;15782 B11520.8;15634 B11520.11;15833 B11520.124;15878 B11520.91;15914 B11520.122"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03708 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-754837) 67108864, degreeTerms% "03708 1;03710 -1;12140 -1;14247 -1;14054 -1;15293 -1;14244 -1;15405 -1;15291 -1;15742 -1;14329 -1;15638 -1;15511 -1;15836 -1;15634 -1;15878 -1;15833 -1;15914 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03710 B11520.0;12140 B11520.99;14054 B11520.93;14244 B11520.85;15291 B11520.86;14247 B11520.98;15293 B11520.94;15405 B11520.121;15742 B11520.88;14329 B11520.100;15511 B11520.10;15634 B11520.11;15833 B11520.124;15638 B11520.13;15836 B11520.96;15878 B11520.91;15914 B11520.122"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03708 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-277805) 16777216, degreeTerms% "03708 1;03709 -1;12226 -1;14320 -1;14174 -1;15364 -1;14317 -1;15417 -1;15362 -1;15782 -1;14329 -1;15638 -1;15511 -1;15836 -1;15634 -1;15878 -1;15833 -1;15914 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03709 B11520.0;12226 B11520.1;14174 B11520.2;14317 B11520.3;15362 B11520.89;14320 B11520.5;15364 B11520.95;15417 B11520.7;15782 B11520.8;14329 B11520.100;15511 B11520.10;15634 B11520.11;15833 B11520.124;15638 B11520.13;15836 B11520.96;15878 B11520.91;15914 B11520.122"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09468 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1057767) 67108864, degreeTerms% "09468 1;09474 -1;17914 -1;19886 -1;19893 -1;21086 -1;23156 -1;27274 -1;27286 -1;31281 -1;23167 -1;27281 -1;27288 -1;31288 -1;30737 -1;37001 -1;37006 -1;38127 -1;34857 -1;35446 -1;35451 -1;36134 -1;38716 -1;39791 -1;39798 -1;40335 -1;38720 -1;39795 -1;39800 -1;40339 -1;40546 -1;40828 -1;40832 -1;40896 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09474 B11520.17;17914 B11520.18;19886 B11520.19;19893 B11520.20;21086 B11520.21;23156 B11520.22;27274 B11520.23;27286 B11520.114;31281 B11520.25;23167 B11520.26;27281 B11520.27;27288 B11520.116;31288 B11520.29;30737 B11520.30;37001 B11520.31;37006 B11520.32;38127 B11520.33;34857 B11520.34;35446 B11520.35;35451 B11520.36;36134 B11520.37;38716 B11520.38;39791 B11520.39;39798 B11520.40;40335 B11520.41;38720 B11520.42;39795 B11520.43;39800 B11520.44;40339 B11520.45;40546 B11520.46;40828 B11520.47;40832 B11520.48;40896 B11520.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09468 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-380691) 33554432, degreeTerms% "09468 1;09473 -1;19367 -1;19886 -1;21018 -1;21086 -1;26955 -1;27274 -1;31134 -1;31281 -1;26968 -1;27281 -1;31146 -1;31288 -1;36943 -1;37001 -1;38098 -1;38127 -1;35239 -1;35446 -1;35992 -1;36134 -1;39686 -1;39791 -1;40259 -1;40335 -1;39690 -1;39795 -1;40263 -1;40339 -1;40752 -1;40828 -1;40860 -1;40896 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09473 B11520.17;19367 B11520.51;19886 B11520.19;21018 B11520.52;21086 B11520.21;26955 B11520.53;27274 B11520.23;31134 B11520.54;31281 B11520.25;26968 B11520.55;27281 B11520.27;31146 B11520.56;31288 B11520.29;36943 B11520.57;37001 B11520.31;38098 B11520.58;38127 B11520.33;35239 B11520.59;35446 B11520.35;35992 B11520.60;36134 B11520.37;39686 B11520.61;39791 B11520.39;40259 B11520.62;40335 B11520.41;39690 B11520.63;39795 B11520.43;40263 B11520.64;40339 B11520.45;40752 B11520.65;40828 B11520.47;40860 B11520.66;40896 B11520.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09468 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-816899) 67108864, degreeTerms% "09468 1;09472 -1;19378 -1;19893 -1;21018 -1;21086 -1;26977 -1;27286 -1;31134 -1;31281 -1;26982 -1;27288 -1;31146 -1;31288 -1;36958 -1;37006 -1;38098 -1;38127 -1;35246 -1;35451 -1;35992 -1;36134 -1;39693 -1;39798 -1;40259 -1;40335 -1;39695 -1;39800 -1;40263 -1;40339 -1;40756 -1;40832 -1;40860 -1;40896 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09472 B11520.17;19378 B11520.103;19893 B11520.20;21018 B11520.52;21086 B11520.21;26977 B11520.68;27286 B11520.114;31134 B11520.54;31281 B11520.25;26982 B11520.76;27288 B11520.116;31146 B11520.56;31288 B11520.29;36958 B11520.70;37006 B11520.32;38098 B11520.58;38127 B11520.33;35246 B11520.104;35451 B11520.36;35992 B11520.60;36134 B11520.37;39693 B11520.72;39798 B11520.40;40259 B11520.62;40335 B11520.41;39695 B11520.78;39800 B11520.44;40263 B11520.64;40339 B11520.45;40756 B11520.74;40832 B11520.48;40860 B11520.66;40896 B11520.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09468 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-990385) 67108864, degreeTerms% "09468 1;09471 -1;22641 -1;23156 -1;26955 -1;27274 -1;26977 -1;27286 -1;31134 -1;31281 -1;30386 -1;30737 -1;36943 -1;37001 -1;36958 -1;37006 -1;38098 -1;38127 -1;38655 -1;38716 -1;39686 -1;39791 -1;39693 -1;39798 -1;40259 -1;40335 -1;40500 -1;40546 -1;40752 -1;40828 -1;40756 -1;40832 -1;40860 -1;40896 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09471 B11520.17;22641 B11520.67;23156 B11520.22;26955 B11520.53;27274 B11520.23;26977 B11520.68;27286 B11520.114;31134 B11520.54;31281 B11520.25;30386 B11520.69;30737 B11520.30;36943 B11520.57;37001 B11520.31;36958 B11520.70;37006 B11520.32;38098 B11520.58;38127 B11520.33;38655 B11520.71;38716 B11520.38;39686 B11520.61;39791 B11520.39;39693 B11520.72;39798 B11520.40;40259 B11520.62;40335 B11520.41;40500 B11520.73;40546 B11520.46;40752 B11520.65;40828 B11520.47;40756 B11520.74;40832 B11520.48;40860 B11520.66;40896 B11520.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09468 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-190357) 16777216, degreeTerms% "09468 1;09470 -1;22652 -1;23167 -1;26968 -1;27281 -1;26982 -1;27288 -1;31146 -1;31288 -1;30386 -1;30737 -1;36943 -1;37001 -1;36958 -1;37006 -1;38098 -1;38127 -1;38659 -1;38720 -1;39690 -1;39795 -1;39695 -1;39800 -1;40263 -1;40339 -1;40500 -1;40546 -1;40752 -1;40828 -1;40756 -1;40832 -1;40860 -1;40896 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09470 B11520.17;22652 B11520.75;23167 B11520.26;26968 B11520.55;27281 B11520.27;26982 B11520.76;27288 B11520.116;31146 B11520.56;31288 B11520.29;30386 B11520.69;30737 B11520.30;36943 B11520.57;37001 B11520.31;36958 B11520.70;37006 B11520.32;38098 B11520.58;38127 B11520.33;38659 B11520.77;38720 B11520.42;39690 B11520.63;39795 B11520.43;39695 B11520.78;39800 B11520.44;40263 B11520.64;40339 B11520.45;40500 B11520.73;40546 B11520.46;40752 B11520.65;40828 B11520.47;40756 B11520.74;40832 B11520.48;40860 B11520.66;40896 B11520.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09468 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-923255) 67108864, degreeTerms% "09468 1;09469 -1;34772 -1;34857 -1;35239 -1;35446 -1;35246 -1;35451 -1;35992 -1;36134 -1;38655 -1;38716 -1;39686 -1;39791 -1;39693 -1;39798 -1;40259 -1;40335 -1;38659 -1;38720 -1;39690 -1;39795 -1;39695 -1;39800 -1;40263 -1;40339 -1;40500 -1;40546 -1;40752 -1;40828 -1;40756 -1;40832 -1;40860 -1;40896 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09469 B11520.17;34772 B11520.79;34857 B11520.34;35239 B11520.59;35446 B11520.35;35246 B11520.104;35451 B11520.36;35992 B11520.60;36134 B11520.37;38655 B11520.71;38716 B11520.38;39686 B11520.61;39791 B11520.39;39693 B11520.72;39798 B11520.40;40259 B11520.62;40335 B11520.41;38659 B11520.77;38720 B11520.42;39690 B11520.63;39795 B11520.43;39695 B11520.78;39800 B11520.44;40263 B11520.64;40339 B11520.45;40500 B11520.73;40546 B11520.46;40752 B11520.65;40828 B11520.47;40756 B11520.74;40832 B11520.48;40860 B11520.66;40896 B11520.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11584
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11600

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03722 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1739779) 67108864, degreeTerms% "03722 1;03724 -1;09480 -1;11691 -1;11760 -1;11931 -1;14274 -2;15305 -2;15411 -2;15753 -2;15657 -1;15841 -1;15883 -1;15918 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03724 B11520.0;09480 B11520.97;11691 B11520.92;11760 B11520.83;11931 B11520.84;14274 B11520.98;15305 B11520.94;15411 B11520.121;15753 B11520.88;14274 B11520.5;15305 B11520.95;15411 B11520.7;15753 B11520.8;15657 B11520.13;15841 B11520.96;15883 B11520.15;15918 B11520.122"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03722 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-394319) 33554432, degreeTerms% "03722 1;03728 -1;09411 -1;11691 -1;11690 -1;11931 -1;14067 -2;15305 -2;15303 -2;15753 -2;15517 -1;15841 -1;15839 -1;15918 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03728 B11520.0;09411 B11520.17;11690 B11520.82;11691 B11520.92;11931 B11520.84;14067 B11520.93;15303 B11520.86;15305 B11520.94;15753 B11520.88;14067 B11520.2;15303 B11520.89;15305 B11520.95;15753 B11520.8;15517 B11520.10;15839 B11520.124;15841 B11520.96;15918 B11520.122"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03722 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2778541) 67108864, degreeTerms% "03722 1;03725 -1;09478 -1;11760 -1;11690 -1;11931 -1;14271 -2;15411 -2;15303 -2;15753 -2;15654 -1;15883 -1;15839 -1;15918 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03725 B11520.0;09478 B11520.81;11690 B11520.82;11760 B11520.83;11931 B11520.84;14271 B11520.85;15303 B11520.86;15411 B11520.121;15753 B11520.88;14271 B11520.3;15303 B11520.89;15411 B11520.7;15753 B11520.8;15654 B11520.11;15839 B11520.124;15883 B11520.15;15918 B11520.122"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03722 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-157755) 16777216, degreeTerms% "03722 1;03723 -1;12165 -1;14274 -1;14067 -1;15305 -1;14271 -1;15411 -1;15303 -1;15753 -1;14347 -1;15657 -1;15517 -1;15841 -1;15654 -1;15883 -1;15839 -1;15918 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03723 B11520.125;12165 B11520.99;14067 B11520.93;14271 B11520.85;15303 B11520.86;14274 B11520.98;15305 B11520.94;15411 B11520.121;15753 B11520.88;14347 B11520.100;15517 B11520.10;15654 B11520.11;15839 B11520.124;15657 B11520.13;15841 B11520.96;15883 B11520.15;15918 B11520.122"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-157755) 16777216, degreeTerms% "03722 1;03723 -1;12165 -1;14274 -1;14067 -1;15305 -1;14271 -1;15411 -1;15303 -1;15753 -1;14347 -1;15657 -1;15517 -1;15841 -1;15654 -1;15883 -1;15839 -1;15918 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09475 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-150029) 67108864, degreeTerms% "09475 1;09480 -1;17915 -1;19887 -1;19894 -1;21087 -1;23160 -2;27276 -2;27287 -2;31283 -2;30740 -1;37002 -1;37007 -1;38128 -1;34858 -1;35447 -1;35452 -1;36135 -1;38717 -2;39792 -2;39799 -2;40336 -2;40547 -1;40829 -1;40833 -1;40897 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09480 B11520.17;17915 B11520.18;19887 B11520.19;19894 B11520.20;21087 B11520.21;23160 B11520.22;27276 B11520.23;27287 B11520.114;31283 B11520.25;23160 B11520.26;27276 B11520.27;27287 B11520.116;31283 B11520.29;30740 B11520.30;37002 B11520.31;37007 B11520.119;38128 B11520.33;34858 B11520.34;35447 B11520.35;35452 B11520.36;36135 B11520.37;38717 B11520.38;39792 B11520.39;39799 B11520.40;40336 B11520.41;38717 B11520.42;39792 B11520.43;39799 B11520.44;40336 B11520.45;40547 B11520.46;40829 B11520.47;40833 B11520.48;40897 B11520.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09475 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-80175) 67108864, degreeTerms% "09475 1;09479 -1;19368 -1;19887 -1;21019 -1;21087 -1;26957 -2;27276 -2;31136 -2;31283 -2;36944 -1;37002 -1;38099 -1;38128 -1;35240 -1;35447 -1;35993 -1;36135 -1;39687 -2;39792 -2;40260 -2;40336 -2;40753 -1;40829 -1;40861 -1;40897 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09479 B11520.17;19368 B11520.51;19887 B11520.19;21019 B11520.52;21087 B11520.21;26957 B11520.53;27276 B11520.23;31136 B11520.54;31283 B11520.25;26957 B11520.55;27276 B11520.27;31136 B11520.56;31283 B11520.29;36944 B11520.57;37002 B11520.31;38099 B11520.58;38128 B11520.33;35240 B11520.59;35447 B11520.35;35993 B11520.60;36135 B11520.37;39687 B11520.61;39792 B11520.39;40260 B11520.62;40336 B11520.41;39687 B11520.63;39792 B11520.43;40260 B11520.64;40336 B11520.45;40753 B11520.65;40829 B11520.47;40861 B11520.66;40897 B11520.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09475 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-67789) 16777216, degreeTerms% "09475 1;09478 -1;19379 -1;19894 -1;21019 -1;21087 -1;26979 -2;27287 -2;31136 -2;31283 -2;36960 -1;37007 -1;38099 -1;38128 -1;35247 -1;35452 -1;35993 -1;36135 -1;39694 -2;39799 -2;40260 -2;40336 -2;40757 -1;40833 -1;40861 -1;40897 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09478 B11520.17;19379 B11520.103;19894 B11520.20;21019 B11520.52;21087 B11520.21;26979 B11520.68;27287 B11520.114;31136 B11520.54;31283 B11520.25;26979 B11520.76;27287 B11520.116;31136 B11520.56;31283 B11520.29;36960 B11520.70;37007 B11520.119;38099 B11520.58;38128 B11520.33;35247 B11520.104;35452 B11520.36;35993 B11520.60;36135 B11520.37;39694 B11520.72;39799 B11520.40;40260 B11520.62;40336 B11520.41;39694 B11520.78;39799 B11520.44;40260 B11520.64;40336 B11520.45;40757 B11520.74;40833 B11520.48;40861 B11520.66;40897 B11520.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09475 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-5729) 8388608, degreeTerms% "09475 1;09477 -1;22645 -1;23160 -1;26957 -1;27276 -1;26979 -1;27287 -1;31136 -1;31283 -1;30389 -1;30740 -1;36944 -1;37002 -1;36960 -1;37007 -1;38099 -1;38128 -1;38656 -1;38717 -1;39687 -1;39792 -1;39694 -1;39799 -1;40260 -1;40336 -1;40501 -1;40547 -1;40753 -1;40829 -1;40757 -1;40833 -1;40861 -1;40897 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09477 B11520.117;22645 B11520.67;23160 B11520.22;26957 B11520.53;27276 B11520.23;26979 B11520.68;27287 B11520.114;31136 B11520.54;31283 B11520.25;30389 B11520.69;30740 B11520.30;36944 B11520.57;37002 B11520.31;36960 B11520.70;37007 B11520.119;38099 B11520.58;38128 B11520.33;38656 B11520.71;38717 B11520.38;39687 B11520.61;39792 B11520.39;39694 B11520.72;39799 B11520.40;40260 B11520.62;40336 B11520.41;40501 B11520.73;40547 B11520.46;40753 B11520.65;40829 B11520.47;40757 B11520.74;40833 B11520.48;40861 B11520.66;40897 B11520.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-5729) 8388608, degreeTerms% "09475 1;09477 -1;22645 -1;23160 -1;26957 -1;27276 -1;26979 -1;27287 -1;31136 -1;31283 -1;30389 -1;30740 -1;36944 -1;37002 -1;36960 -1;37007 -1;38099 -1;38128 -1;38656 -1;38717 -1;39687 -1;39792 -1;39694 -1;39799 -1;40260 -1;40336 -1;40501 -1;40547 -1;40753 -1;40829 -1;40757 -1;40833 -1;40861 -1;40897 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09475 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-33437) 2097152, degreeTerms% "09475 1;09476 -1;34773 -1;34858 -1;35240 -1;35447 -1;35247 -1;35452 -1;35993 -1;36135 -1;38656 -2;38717 -2;39687 -2;39792 -2;39694 -2;39799 -2;40260 -2;40336 -2;40501 -1;40547 -1;40753 -1;40829 -1;40757 -1;40833 -1;40861 -1;40897 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09476 B11520.17;34773 B11520.79;34858 B11520.34;35240 B11520.59;35447 B11520.35;35247 B11520.104;35452 B11520.36;35993 B11520.60;36135 B11520.37;38656 B11520.71;38717 B11520.38;39687 B11520.61;39792 B11520.39;39694 B11520.72;39799 B11520.40;40260 B11520.62;40336 B11520.41;38656 B11520.77;38717 B11520.42;39687 B11520.63;39792 B11520.43;39694 B11520.78;39799 B11520.44;40260 B11520.64;40336 B11520.45;40501 B11520.73;40547 B11520.46;40753 B11520.65;40829 B11520.47;40757 B11520.74;40833 B11520.48;40861 B11520.66;40897 B11520.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03736 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-680585) 33554432, degreeTerms% "03736 1;03739 -1;09486 -1;11723 -2;11936 -1;14253 -1;15343 -2;15759 -1;14326 -1;15400 -2;15787 -1;15644 -1;15866 -2;15923 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03739 B11520.0;09486 B11520.97;11723 B11520.92;11723 B11520.83;11936 B11520.84;14253 B11520.98;15343 B11520.94;15343 B11520.87;15759 B11520.88;14326 B11520.5;15400 B11520.95;15400 B11520.90;15787 B11520.8;15644 B11520.13;15866 B11520.96;15866 B11520.91;15923 B11520.122"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03736 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-165017) 33554432, degreeTerms% "03736 1;03743 -1;09429 -1;11723 -1;11704 -1;11936 -1;14079 -1;15343 -1;15317 -1;15759 -1;14205 -1;15400 -1;15374 -1;15787 -1;15535 -1;15866 -1;15849 -1;15923 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03743 B11520.123;09429 B11520.17;11704 B11520.82;11723 B11520.92;11936 B11520.84;14079 B11520.93;15317 B11520.86;15343 B11520.94;15759 B11520.88;14205 B11520.2;15374 B11520.89;15400 B11520.95;15787 B11520.8;15535 B11520.10;15849 B11520.124;15866 B11520.96;15923 B11520.122"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-165017) 33554432, degreeTerms% "03736 1;03743 -1;09429 -1;11723 -1;11704 -1;11936 -1;14079 -1;15343 -1;15317 -1;15759 -1;14205 -1;15400 -1;15374 -1;15787 -1;15535 -1;15866 -1;15849 -1;15923 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03736 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-318537) 67108864, degreeTerms% "03736 1;03738 -1;12146 -1;14253 -1;14079 -2;15343 -2;15317 -1;15759 -1;14335 -1;15644 -1;15535 -2;15866 -2;15849 -1;15923 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03738 B11520.0;12146 B11520.99;14079 B11520.93;14079 B11520.85;15317 B11520.86;14253 B11520.98;15343 B11520.94;15343 B11520.87;15759 B11520.88;14335 B11520.100;15535 B11520.10;15535 B11520.11;15849 B11520.124;15644 B11520.13;15866 B11520.96;15866 B11520.91;15923 B11520.122"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03736 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-738913) 33554432, degreeTerms% "03736 1;03737 -1;12232 -1;14326 -1;14205 -2;15400 -2;15374 -1;15787 -1;14335 -1;15644 -1;15535 -2;15866 -2;15849 -1;15923 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03737 B11520.0;12232 B11520.1;14205 B11520.2;14205 B11520.3;15374 B11520.89;14326 B11520.5;15400 B11520.95;15400 B11520.90;15787 B11520.8;14335 B11520.100;15535 B11520.10;15535 B11520.11;15849 B11520.124;15644 B11520.13;15866 B11520.96;15866 B11520.91;15923 B11520.122"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11600
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11616

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09481 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1894241) 67108864, degreeTerms% "09481 1;09486 -1;17916 -1;19889 -2;21088 -1;23157 -1;27278 -2;31284 -1;23168 -1;27285 -2;31289 -1;30738 -1;37004 -2;38129 -1;34859 -1;35448 -2;36136 -1;38718 -1;39793 -2;40337 -1;38721 -1;39797 -2;40340 -1;40548 -1;40830 -2;40898 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09486 B11520.17;17916 B11520.18;19889 B11520.19;19889 B11520.20;21088 B11520.21;23157 B11520.22;27278 B11520.23;27278 B11520.24;31284 B11520.25;23168 B11520.26;27285 B11520.27;27285 B11520.28;31289 B11520.29;30738 B11520.30;37004 B11520.31;37004 B11520.32;38129 B11520.33;34859 B11520.34;35448 B11520.35;35448 B11520.36;36136 B11520.37;38718 B11520.38;39793 B11520.39;39793 B11520.40;40337 B11520.41;38721 B11520.42;39797 B11520.43;39797 B11520.44;40340 B11520.45;40548 B11520.46;40830 B11520.47;40830 B11520.48;40898 B11520.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09481 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-177693) 67108864, degreeTerms% "09481 1;09485 -1;19373 -1;19889 -1;21021 -1;21088 -1;26959 -1;27278 -1;31137 -1;31284 -1;26972 -1;27285 -1;31147 -1;31289 -1;36947 -1;37004 -1;38100 -1;38129 -1;35243 -1;35448 -1;35994 -1;36136 -1;39688 -1;39793 -1;40261 -1;40337 -1;39692 -1;39797 -1;40264 -1;40340 -1;40754 -1;40830 -1;40862 -1;40898 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09485 B11520.50;19373 B11520.51;19889 B11520.19;21021 B11520.52;21088 B11520.21;26959 B11520.53;27278 B11520.23;31137 B11520.54;31284 B11520.25;26972 B11520.55;27285 B11520.27;31147 B11520.56;31289 B11520.29;36947 B11520.57;37004 B11520.31;38100 B11520.58;38129 B11520.33;35243 B11520.59;35448 B11520.35;35994 B11520.60;36136 B11520.37;39688 B11520.61;39793 B11520.39;40261 B11520.62;40337 B11520.41;39692 B11520.63;39797 B11520.43;40264 B11520.64;40340 B11520.45;40754 B11520.65;40830 B11520.47;40862 B11520.66;40898 B11520.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-177693) 67108864, degreeTerms% "09481 1;09485 -1;19373 -1;19889 -1;21021 -1;21088 -1;26959 -1;27278 -1;31137 -1;31284 -1;26972 -1;27285 -1;31147 -1;31289 -1;36947 -1;37004 -1;38100 -1;38129 -1;35243 -1;35448 -1;35994 -1;36136 -1;39688 -1;39793 -1;40261 -1;40337 -1;39692 -1;39797 -1;40264 -1;40340 -1;40754 -1;40830 -1;40862 -1;40898 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09481 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-19731) 33554432, degreeTerms% "09481 1;09484 -1;22642 -1;23157 -1;26959 -2;27278 -2;31137 -1;31284 -1;30387 -1;30738 -1;36947 -2;37004 -2;38100 -1;38129 -1;38657 -1;38718 -1;39688 -2;39793 -2;40261 -1;40337 -1;40502 -1;40548 -1;40754 -2;40830 -2;40862 -1;40898 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09484 B11520.17;22642 B11520.67;23157 B11520.22;26959 B11520.53;27278 B11520.23;26959 B11520.68;27278 B11520.24;31137 B11520.54;31284 B11520.25;30387 B11520.69;30738 B11520.30;36947 B11520.57;37004 B11520.31;36947 B11520.70;37004 B11520.32;38100 B11520.58;38129 B11520.33;38657 B11520.71;38718 B11520.38;39688 B11520.61;39793 B11520.39;39688 B11520.72;39793 B11520.40;40261 B11520.62;40337 B11520.41;40502 B11520.73;40548 B11520.46;40754 B11520.65;40830 B11520.47;40754 B11520.74;40830 B11520.48;40862 B11520.66;40898 B11520.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09481 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-4273) 33554432, degreeTerms% "09481 1;09483 -1;22653 -1;23168 -1;26972 -2;27285 -2;31147 -1;31289 -1;30387 -1;30738 -1;36947 -2;37004 -2;38100 -1;38129 -1;38660 -1;38721 -1;39692 -2;39797 -2;40264 -1;40340 -1;40502 -1;40548 -1;40754 -2;40830 -2;40862 -1;40898 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09483 B11520.17;22653 B11520.75;23168 B11520.26;26972 B11520.55;27285 B11520.27;26972 B11520.76;27285 B11520.28;31147 B11520.56;31289 B11520.29;30387 B11520.69;30738 B11520.30;36947 B11520.57;37004 B11520.31;36947 B11520.70;37004 B11520.32;38100 B11520.58;38129 B11520.33;38660 B11520.77;38721 B11520.42;39692 B11520.63;39797 B11520.43;39692 B11520.78;39797 B11520.44;40264 B11520.64;40340 B11520.45;40502 B11520.73;40548 B11520.46;40754 B11520.65;40830 B11520.47;40754 B11520.74;40830 B11520.48;40862 B11520.66;40898 B11520.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09481 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-4229) 262144, degreeTerms% "09481 1;09482 -1;34774 -1;34859 -1;35243 -2;35448 -2;35994 -1;36136 -1;38657 -1;38718 -1;39688 -2;39793 -2;40261 -1;40337 -1;38660 -1;38721 -1;39692 -2;39797 -2;40264 -1;40340 -1;40502 -1;40548 -1;40754 -2;40830 -2;40862 -1;40898 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09482 B11520.17;34774 B11520.79;34859 B11520.34;35243 B11520.59;35448 B11520.35;35243 B11520.80;35448 B11520.36;35994 B11520.60;36136 B11520.37;38657 B11520.71;38718 B11520.38;39688 B11520.61;39793 B11520.39;39688 B11520.72;39793 B11520.40;40261 B11520.62;40337 B11520.41;38660 B11520.77;38721 B11520.42;39692 B11520.63;39797 B11520.43;39692 B11520.78;39797 B11520.44;40264 B11520.64;40340 B11520.45;40502 B11520.73;40548 B11520.46;40754 B11520.65;40830 B11520.47;40754 B11520.74;40830 B11520.48;40862 B11520.66;40898 B11520.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03750 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-917263) 33554432, degreeTerms% "03750 1;03752 -1;09491 -1;11730 -2;11941 -1;14281 -2;15357 -2;15386 -2;15770 -2;15662 -1;15873 -2;15927 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03752 B11520.0;09491 B11520.97;11730 B11520.92;11730 B11520.106;11941 B11520.84;14281 B11520.98;15357 B11520.94;15386 B11520.87;15770 B11520.88;14281 B11520.111;15386 B11520.95;15357 B11520.90;15770 B11520.108;15662 B11520.13;15873 B11520.96;15873 B11520.110;15927 B11520.122"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03750 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-174447) 16777216, degreeTerms% "03750 1;03756 -1;09436 -1;11730 -1;11709 -1;11941 -1;14098 -1;15357 -1;15327 -2;15770 -2;14186 -1;15386 -1;15548 -1;15873 -1;15854 -1;15927 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03756 B11520.127;09436 B11520.17;11709 B11520.82;11730 B11520.92;11941 B11520.84;14098 B11520.93;15327 B11520.86;15357 B11520.94;15770 B11520.88;14186 B11520.2;15327 B11520.107;15386 B11520.95;15770 B11520.108;15548 B11520.10;15854 B11520.124;15873 B11520.96;15927 B11520.122"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03750 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-174447) 16777216, degreeTerms% "03750 1;03756 -1;09436 -1;11730 -1;11709 -1;11941 -1;14186 -1;15386 -1;15327 -2;15770 -2;14098 -1;15357 -1;15548 -1;15873 -1;15854 -1;15927 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03756 B11520.127;09436 B11520.17;11709 B11520.82;11730 B11520.92;11941 B11520.84;14098 B11520.93;15327 B11520.86;15357 B11520.94;15770 B11520.88;14186 B11520.2;15327 B11520.107;15386 B11520.95;15770 B11520.108;15548 B11520.10;15854 B11520.124;15873 B11520.96;15927 B11520.122"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03750 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-370651) 33554432, degreeTerms% "03750 1;03751 -1;12177 -1;14281 -1;14098 -1;15357 -1;14186 -1;15386 -1;15327 -1;15770 -1;14352 -1;15662 -1;15548 -2;15873 -2;15854 -1;15927 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03751 B11520.127;12177 B11520.99;14098 B11520.93;14186 B11520.85;15327 B11520.86;14281 B11520.98;15357 B11520.94;15386 B11520.87;15770 B11520.88;14352 B11520.100;15548 B11520.10;15548 B11520.109;15854 B11520.124;15662 B11520.13;15873 B11520.96;15873 B11520.110;15927 B11520.122"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03750 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-370651) 33554432, degreeTerms% "03750 1;03751 -1;12177 -1;14281 -1;14186 -1;15386 -1;14098 -1;15357 -1;15327 -1;15770 -1;14352 -1;15662 -1;15548 -2;15873 -2;15854 -1;15927 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03751 B11520.127;12177 B11520.99;14098 B11520.93;14186 B11520.85;15327 B11520.86;14281 B11520.98;15357 B11520.94;15386 B11520.87;15770 B11520.88;14352 B11520.100;15548 B11520.10;15548 B11520.109;15854 B11520.124;15662 B11520.13;15873 B11520.96;15873 B11520.110;15927 B11520.122"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09487 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (130827) 33554432, degreeTerms% "09487 1;09491 -1;17917 -1;19890 -2;21089 -1;23161 -2;27280 -2;27283 -2;31286 -2;30741 -1;37005 -2;38130 -1;34860 -1;35449 -2;36137 -1;38719 -2;39794 -2;39796 -2;40338 -2;40549 -1;40831 -2;40899 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09491 B11520.17;17917 B11520.18;19890 B11520.19;19890 B11520.128;21089 B11520.21;23161 B11520.22;27280 B11520.23;27283 B11520.24;31286 B11520.25;23161 B11520.129;27283 B11520.27;27280 B11520.28;31286 B11520.130;30741 B11520.30;37005 B11520.31;37005 B11520.131;38130 B11520.33;34860 B11520.34;35449 B11520.35;35449 B11520.132;36137 B11520.37;38719 B11520.38;39794 B11520.39;39796 B11520.40;40338 B11520.41;38719 B11520.133;39796 B11520.43;39794 B11520.44;40338 B11520.134;40549 B11520.46;40831 B11520.47;40831 B11520.135;40899 B11520.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09487 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-55565) 67108864, degreeTerms% "09487 1;09490 -1;19374 -1;19890 -1;21022 -1;21089 -1;26961 -1;27280 -1;31139 -2;31286 -2;26970 -1;27283 -1;36949 -1;37005 -1;38101 -1;38130 -1;35244 -1;35449 -1;35995 -1;36137 -1;39689 -1;39794 -1;40262 -2;40338 -2;39691 -1;39796 -1;40755 -1;40831 -1;40863 -1;40899 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09490 B11520.136;19374 B11520.51;19890 B11520.19;21022 B11520.52;21089 B11520.21;26961 B11520.53;27280 B11520.23;31139 B11520.54;31286 B11520.25;26970 B11520.55;27283 B11520.27;31139 B11520.137;31286 B11520.130;36949 B11520.57;37005 B11520.31;38101 B11520.58;38130 B11520.33;35244 B11520.59;35449 B11520.35;35995 B11520.60;36137 B11520.37;39689 B11520.61;39794 B11520.39;40262 B11520.62;40338 B11520.41;39691 B11520.63;39796 B11520.43;40262 B11520.138;40338 B11520.134;40755 B11520.65;40831 B11520.47;40863 B11520.66;40899 B11520.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09487 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-55565) 67108864, degreeTerms% "09487 1;09490 -1;19374 -1;19890 -1;21022 -1;21089 -1;26970 -1;27283 -1;31139 -2;31286 -2;26961 -1;27280 -1;36949 -1;37005 -1;38101 -1;38130 -1;35244 -1;35449 -1;35995 -1;36137 -1;39691 -1;39796 -1;40262 -2;40338 -2;39689 -1;39794 -1;40755 -1;40831 -1;40863 -1;40899 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09490 B11520.136;19374 B11520.51;19890 B11520.19;21022 B11520.52;21089 B11520.21;26961 B11520.53;27280 B11520.23;31139 B11520.54;31286 B11520.25;26970 B11520.55;27283 B11520.27;31139 B11520.137;31286 B11520.130;36949 B11520.57;37005 B11520.31;38101 B11520.58;38130 B11520.33;35244 B11520.59;35449 B11520.35;35995 B11520.60;36137 B11520.37;39689 B11520.61;39794 B11520.39;40262 B11520.62;40338 B11520.41;39691 B11520.63;39796 B11520.43;40262 B11520.138;40338 B11520.134;40755 B11520.65;40831 B11520.47;40863 B11520.66;40899 B11520.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09487 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (183029) 33554432, degreeTerms% "09487 1;09489 -1;22646 -1;23161 -1;26961 -1;27280 -1;26970 -1;27283 -1;31139 -1;31286 -1;30390 -1;30741 -1;36949 -2;37005 -2;38101 -1;38130 -1;38658 -1;38719 -1;39689 -1;39794 -1;39691 -1;39796 -1;40262 -1;40338 -1;40503 -1;40549 -1;40755 -2;40831 -2;40863 -1;40899 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09489 B11520.136;22646 B11520.67;23161 B11520.22;26961 B11520.53;27280 B11520.23;26970 B11520.68;27283 B11520.24;31139 B11520.54;31286 B11520.25;30390 B11520.69;30741 B11520.30;36949 B11520.57;37005 B11520.31;36949 B11520.139;37005 B11520.131;38101 B11520.58;38130 B11520.33;38658 B11520.71;38719 B11520.38;39689 B11520.61;39794 B11520.39;39691 B11520.72;39796 B11520.40;40262 B11520.62;40338 B11520.41;40503 B11520.73;40549 B11520.46;40755 B11520.65;40831 B11520.47;40755 B11520.140;40831 B11520.135;40863 B11520.66;40899 B11520.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09487 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (183029) 33554432, degreeTerms% "09487 1;09489 -1;22646 -1;23161 -1;26970 -1;27283 -1;26961 -1;27280 -1;31139 -1;31286 -1;30390 -1;30741 -1;36949 -2;37005 -2;38101 -1;38130 -1;38658 -1;38719 -1;39691 -1;39796 -1;39689 -1;39794 -1;40262 -1;40338 -1;40503 -1;40549 -1;40755 -2;40831 -2;40863 -1;40899 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09489 B11520.136;22646 B11520.67;23161 B11520.22;26961 B11520.53;27280 B11520.23;26970 B11520.68;27283 B11520.24;31139 B11520.54;31286 B11520.25;30390 B11520.69;30741 B11520.30;36949 B11520.57;37005 B11520.31;36949 B11520.139;37005 B11520.131;38101 B11520.58;38130 B11520.33;38658 B11520.71;38719 B11520.38;39689 B11520.61;39794 B11520.39;39691 B11520.72;39796 B11520.40;40262 B11520.62;40338 B11520.41;40503 B11520.73;40549 B11520.46;40755 B11520.65;40831 B11520.47;40755 B11520.140;40831 B11520.135;40863 B11520.66;40899 B11520.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11616
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11632

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09487 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1253525) 67108864, degreeTerms% "09487 1;09488 -1;34775 -1;34860 -1;35244 -2;35449 -2;35995 -1;36137 -1;38658 -2;38719 -2;39689 -2;39794 -2;39691 -2;39796 -2;40262 -2;40338 -2;40503 -1;40549 -1;40755 -2;40831 -2;40863 -1;40899 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09488 B11520.17;34775 B11520.79;34860 B11520.34;35244 B11520.59;35449 B11520.35;35244 B11520.141;35449 B11520.132;35995 B11520.60;36137 B11520.37;38658 B11520.71;38719 B11520.38;39689 B11520.61;39794 B11520.39;39691 B11520.72;39796 B11520.40;40262 B11520.62;40338 B11520.41;38658 B11520.142;38719 B11520.133;39691 B11520.63;39796 B11520.43;39689 B11520.78;39794 B11520.44;40262 B11520.138;40338 B11520.134;40503 B11520.73;40549 B11520.46;40755 B11520.65;40831 B11520.47;40755 B11520.140;40831 B11520.135;40863 B11520.66;40899 B11520.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09492 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-6167373) 67108864, degreeTerms% "09492 1;09494 -1;18200 -1;20103 -1;20109 -1;21095 -1;24856 -1;28442 -1;28450 -1;31382 -1;27398 -1;28457 -2;31299 -2;31398 -2;37037 -1;38266 -2;38807 -2;27403 -1;31306 -1;28468 -1;31403 -1;28472 -1;38274 -1;37051 -1;38816 -1;38286 -1;38830 -2;40907 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09494 B11520.143;18200 B11520.144;20103 B11520.145;20109 B11520.146;21095 B11520.147;24856 B11520.148;28442 B11520.149;28450 B11520.150;31382 B11520.151;27398 B11520.152;28457 B11520.153;31299 B11520.154;31398 B11520.155;28457 B11520.156;37037 B11520.157;38266 B11520.158;38807 B11520.159;27403 B11520.160;31306 B11520.161;28468 B11520.162;31403 B11520.163;28472 B11520.164;38274 B11520.165;37051 B11520.166;38816 B11520.167;31299 B11520.168;38266 B11520.169;38286 B11520.170;38830 B11520.171;31398 B11520.172;38807 B11520.173;38830 B11520.174;40907 B11520.175"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09492 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (58619) 33554432, degreeTerms% "09492 1;09495 -1;18210 -1;20103 -1;20115 -1;21095 -1;27415 -1;28442 -2;31292 -2;31382 -2;24856 -1;28457 -1;28472 -1;31398 -1;37037 -1;38274 -2;38807 -2;27417 -1;31306 -1;28475 -1;31403 -1;38280 -1;38816 -2;28450 -1;38266 -1;37051 -1;38830 -1;40907 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09495 B11520.143;18210 B11520.176;20103 B11520.145;20115 B11520.177;21095 B11520.147;27415 B11520.178;28442 B11520.149;31292 B11520.179;31382 B11520.151;24856 B11520.180;28457 B11520.153;28472 B11520.181;31398 B11520.155;28442 B11520.182;37037 B11520.157;38274 B11520.183;38807 B11520.159;27417 B11520.184;31306 B11520.161;28475 B11520.185;31403 B11520.163;31292 B11520.186;38274 B11520.165;38280 B11520.187;38816 B11520.167;28450 B11520.188;38266 B11520.169;37051 B11520.189;38830 B11520.171;31382 B11520.190;38807 B11520.173;38816 B11520.191;40907 B11520.175"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09492 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (3069867) 67108864, degreeTerms% "09492 1;09493 -1;18214 -1;20109 -1;20115 -1;21095 -1;27417 -1;28450 -1;31292 -1;31382 -1;27403 -1;31299 -1;28472 -1;31398 -1;31306 -1;38266 -1;38274 -1;38807 -1;24867 -1;28468 -2;28475 -2;31403 -2;37051 -2;38280 -1;38816 -2;38286 -1;38830 -2;40907 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09493 B11520.143;18214 B11520.192;20109 B11520.146;20115 B11520.177;21095 B11520.147;27417 B11520.193;28450 B11520.150;31292 B11520.179;31382 B11520.151;27403 B11520.194;31299 B11520.154;28472 B11520.181;31398 B11520.155;31306 B11520.195;38266 B11520.158;38274 B11520.183;38807 B11520.159;24867 B11520.196;28468 B11520.162;28475 B11520.185;31403 B11520.163;28475 B11520.197;37051 B11520.166;38280 B11520.187;38816 B11520.167;28468 B11520.198;38286 B11520.170;37051 B11520.189;38830 B11520.171;31403 B11520.199;38830 B11520.174;38816 B11520.191;40907 B11520.175"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09492 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (58619) 33554432, degreeTerms% "09492 1;09495 -1;18210 -1;24856 -1;27415 -1;28442 -2;27417 -1;28450 -1;31292 -2;31382 -2;20103 -1;28457 -1;37037 -1;31306 -1;38266 -1;38274 -2;38807 -2;20115 -1;28472 -1;28475 -1;37051 -1;38280 -1;38816 -2;21095 -1;31398 -1;31403 -1;38830 -1;40907 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09495 B11520.143;18210 B11520.176;20103 B11520.145;20115 B11520.177;21095 B11520.147;27415 B11520.178;28442 B11520.149;31292 B11520.179;31382 B11520.151;24856 B11520.180;28457 B11520.153;28472 B11520.181;31398 B11520.155;28442 B11520.182;37037 B11520.157;38274 B11520.183;38807 B11520.159;27417 B11520.184;31306 B11520.161;28475 B11520.185;31403 B11520.163;31292 B11520.186;38274 B11520.165;38280 B11520.187;38816 B11520.167;28450 B11520.188;38266 B11520.169;37051 B11520.189;38830 B11520.171;31382 B11520.190;38807 B11520.173;38816 B11520.191;40907 B11520.175"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09492 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-6167373) 67108864, degreeTerms% "09492 1;09494 -1;18200 -1;27398 -1;24856 -1;28457 -2;27403 -1;31299 -2;28472 -1;31398 -2;20103 -1;28442 -1;37037 -1;31306 -1;38266 -2;38274 -1;38807 -2;20109 -1;28450 -1;28468 -1;38286 -1;37051 -1;38830 -2;21095 -1;31382 -1;31403 -1;38816 -1;40907 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09494 B11520.143;18200 B11520.144;20103 B11520.145;20109 B11520.146;21095 B11520.147;24856 B11520.148;28442 B11520.149;28450 B11520.150;31382 B11520.151;27398 B11520.152;28457 B11520.153;31299 B11520.154;31398 B11520.155;28457 B11520.156;37037 B11520.157;38266 B11520.158;38807 B11520.159;27403 B11520.160;31306 B11520.161;28468 B11520.162;31403 B11520.163;28472 B11520.164;38274 B11520.165;37051 B11520.166;38816 B11520.167;31299 B11520.168;38266 B11520.169;38286 B11520.170;38830 B11520.171;31398 B11520.172;38807 B11520.173;38830 B11520.174;40907 B11520.175"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09492 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (3069867) 67108864, degreeTerms% "09492 1;09493 -1;18214 -1;27403 -1;27417 -1;31306 -1;24867 -1;28468 -2;28475 -2;31403 -2;20115 -1;28472 -1;31292 -1;38274 -1;37051 -2;38280 -1;38816 -2;20109 -1;31299 -1;28450 -1;38266 -1;38286 -1;38830 -2;21095 -1;31398 -1;31382 -1;38807 -1;40907 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09493 B11520.143;18214 B11520.192;20109 B11520.146;20115 B11520.177;21095 B11520.147;27417 B11520.193;28450 B11520.150;31292 B11520.179;31382 B11520.151;27403 B11520.194;31299 B11520.154;28472 B11520.181;31398 B11520.155;31306 B11520.195;38266 B11520.158;38274 B11520.183;38807 B11520.159;24867 B11520.196;28468 B11520.162;28475 B11520.185;31403 B11520.163;28475 B11520.197;37051 B11520.166;38280 B11520.187;38816 B11520.167;28468 B11520.198;38286 B11520.170;37051 B11520.189;38830 B11520.171;31403 B11520.199;38830 B11520.174;38816 B11520.191;40907 B11520.175"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09496 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2767939) 33554432, degreeTerms% "09496 1;09500 -1;18201 -1;20104 -2;21096 -1;24857 -1;28443 -2;31383 -1;27399 -2;28459 -2;31301 -2;31399 -2;28460 -2;37039 -2;38267 -2;38808 -2;31302 -1;38273 -2;38831 -1;31400 -1;38815 -2;40908 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09500 B11520.200;18201 B11520.144;20104 B11520.145;20104 B11520.146;21096 B11520.147;24857 B11520.148;28443 B11520.149;28443 B11520.150;31383 B11520.151;27399 B11520.152;28459 B11520.153;31301 B11520.154;31399 B11520.155;28460 B11520.156;37039 B11520.157;38267 B11520.158;38808 B11520.159;27399 B11520.160;31301 B11520.161;28459 B11520.162;31399 B11520.163;28460 B11520.164;38267 B11520.165;37039 B11520.166;38808 B11520.167;31302 B11520.168;38273 B11520.169;38273 B11520.201;38831 B11520.171;31400 B11520.172;38815 B11520.173;38815 B11520.202;40908 B11520.175"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09496 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-4811815) 33554432, degreeTerms% "09496 1;09499 -1;18211 -1;20104 -1;20116 -1;21096 -1;27416 -1;28443 -1;31293 -1;31383 -1;24863 -1;28459 -1;28473 -2;31399 -2;28448 -1;37039 -1;38276 -2;38808 -2;27408 -1;31301 -1;31297 -1;38267 -1;28453 -1;38273 -1;37052 -1;38831 -1;31389 -1;38815 -1;38817 -1;40908 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09499 B11520.203;18211 B11520.176;20104 B11520.145;20116 B11520.177;21096 B11520.147;27416 B11520.178;28443 B11520.149;31293 B11520.179;31383 B11520.151;24863 B11520.180;28459 B11520.153;28473 B11520.181;31399 B11520.155;28448 B11520.182;37039 B11520.157;38276 B11520.183;38808 B11520.159;27408 B11520.184;31301 B11520.161;28473 B11520.185;31399 B11520.163;31297 B11520.186;38267 B11520.165;38276 B11520.204;38808 B11520.167;28453 B11520.188;38273 B11520.169;37052 B11520.189;38831 B11520.171;31389 B11520.190;38815 B11520.173;38817 B11520.191;40908 B11520.175"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09496 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-4811815) 33554432, degreeTerms% "09496 1;09499 -1;18211 -1;20104 -1;20116 -1;21096 -1;27416 -1;28443 -1;31293 -1;31383 -1;27408 -1;31301 -1;28473 -2;31399 -2;31297 -1;38267 -1;38276 -2;38808 -2;24863 -1;28459 -1;28448 -1;37039 -1;28453 -1;38273 -1;37052 -1;38831 -1;31389 -1;38815 -1;38817 -1;40908 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09499 B11520.203;18211 B11520.176;20104 B11520.145;20116 B11520.177;21096 B11520.147;27416 B11520.178;28443 B11520.149;31293 B11520.179;31383 B11520.151;24863 B11520.180;28459 B11520.153;28473 B11520.181;31399 B11520.155;28448 B11520.182;37039 B11520.157;38276 B11520.183;38808 B11520.159;27408 B11520.184;31301 B11520.161;28473 B11520.185;31399 B11520.163;31297 B11520.186;38267 B11520.165;38276 B11520.204;38808 B11520.167;28453 B11520.188;38273 B11520.169;37052 B11520.189;38831 B11520.171;31389 B11520.190;38815 B11520.173;38817 B11520.191;40908 B11520.175"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09496 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-6539243) 33554432, degreeTerms% "09496 1;09498 -1;18212 -1;24857 -1;27416 -2;28443 -2;31293 -1;31383 -1;20108 -2;28460 -2;28448 -2;37039 -2;31297 -2;38267 -2;38276 -2;38808 -2;21099 -1;31400 -1;31389 -2;38815 -2;38817 -1;40908 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09498 B11520.200;18212 B11520.205;24857 B11520.148;27416 B11520.178;28443 B11520.149;27416 B11520.193;28443 B11520.150;31293 B11520.179;31383 B11520.151;20108 B11520.206;28460 B11520.156;28448 B11520.182;37039 B11520.157;31297 B11520.207;38267 B11520.158;38276 B11520.183;38808 B11520.159;20108 B11520.208;28460 B11520.164;31297 B11520.186;38267 B11520.165;28448 B11520.197;37039 B11520.166;38276 B11520.204;38808 B11520.167;21099 B11520.209;31400 B11520.172;31389 B11520.190;38815 B11520.173;31389 B11520.210;38815 B11520.202;38817 B11520.191;40908 B11520.175"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09496 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1371361) 33554432, degreeTerms% "09496 1;09497 -1;18206 -1;27399 -1;24863 -1;28459 -1;27408 -1;31301 -1;28473 -1;31399 -1;20108 -1;28460 -1;28448 -1;37039 -1;31297 -1;38267 -1;38276 -1;38808 -1;20111 -1;31302 -1;28453 -2;38273 -2;37052 -1;38831 -1;21099 -1;31400 -1;31389 -2;38815 -2;38817 -1;40908 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09497 B11520.203;18206 B11520.211;27399 B11520.152;24863 B11520.180;28459 B11520.153;27408 B11520.194;31301 B11520.154;28473 B11520.181;31399 B11520.155;20108 B11520.206;28460 B11520.156;28448 B11520.182;37039 B11520.157;31297 B11520.207;38267 B11520.158;38276 B11520.183;38808 B11520.159;20111 B11520.212;31302 B11520.168;28453 B11520.188;38273 B11520.169;28453 B11520.198;38273 B11520.201;37052 B11520.189;38831 B11520.171;21099 B11520.209;31400 B11520.172;31389 B11520.190;38815 B11520.173;31389 B11520.210;38815 B11520.202;38817 B11520.191;40908 B11520.175"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09496 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1371361) 33554432, degreeTerms% "09496 1;09497 -1;18206 -1;27399 -1;27408 -1;31301 -1;24863 -1;28459 -1;28473 -1;31399 -1;20108 -1;28460 -1;31297 -1;38267 -1;28448 -1;37039 -1;38276 -1;38808 -1;20111 -1;31302 -1;28453 -2;38273 -2;37052 -1;38831 -1;21099 -1;31400 -1;31389 -2;38815 -2;38817 -1;40908 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09497 B11520.203;18206 B11520.211;27399 B11520.152;24863 B11520.180;28459 B11520.153;27408 B11520.194;31301 B11520.154;28473 B11520.181;31399 B11520.155;20108 B11520.206;28460 B11520.156;28448 B11520.182;37039 B11520.157;31297 B11520.207;38267 B11520.158;38276 B11520.183;38808 B11520.159;20111 B11520.212;31302 B11520.168;28453 B11520.188;38273 B11520.169;28453 B11520.198;38273 B11520.201;37052 B11520.189;38831 B11520.171;21099 B11520.209;31400 B11520.172;31389 B11520.190;38815 B11520.173;31389 B11520.210;38815 B11520.202;38817 B11520.191;40908 B11520.175"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09501 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1413977) 33554432, degreeTerms% "09501 1;09503 -1;18203 -1;20105 -1;20113 -1;21097 -1;24859 -1;28444 -3;28454 -2;31385 -3;27401 -1;31294 -2;37040 -1;38268 -3;38809 -2;27409 -1;31307 -1;28470 -1;31404 -1;37053 -1;38821 -3;38282 -1;40909 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09503 B11520.143;18203 B11520.144;20105 B11520.145;20113 B11520.146;21097 B11520.147;24859 B11520.148;28444 B11520.149;28454 B11520.150;31385 B11520.151;27401 B11520.152;28444 B11520.153;31294 B11520.154;31385 B11520.155;28444 B11520.156;37040 B11520.157;38268 B11520.158;38809 B11520.159;27409 B11520.160;31307 B11520.161;28470 B11520.162;31404 B11520.163;28454 B11520.164;38268 B11520.213;37053 B11520.166;38821 B11520.167;31294 B11520.168;38268 B11520.169;38282 B11520.170;38821 B11520.171;31385 B11520.172;38809 B11520.214;38821 B11520.174;40909 B11520.175"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09501 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1413977) 33554432, degreeTerms% "09501 1;09503 -1;18203 -1;20105 -1;20113 -1;21097 -1;27401 -1;28444 -3;31294 -2;31385 -3;24859 -1;28454 -2;37040 -1;38268 -3;38809 -2;27409 -1;31307 -1;28470 -1;31404 -1;38282 -1;38821 -3;37053 -1;40909 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09503 B11520.143;18203 B11520.144;20105 B11520.145;20113 B11520.146;21097 B11520.147;24859 B11520.148;28444 B11520.149;28454 B11520.150;31385 B11520.151;27401 B11520.152;28444 B11520.153;31294 B11520.154;31385 B11520.155;28444 B11520.156;37040 B11520.157;38268 B11520.158;38809 B11520.159;27409 B11520.160;31307 B11520.161;28470 B11520.162;31404 B11520.163;28454 B11520.164;38268 B11520.213;37053 B11520.166;38821 B11520.167;31294 B11520.168;38268 B11520.169;38282 B11520.170;38821 B11520.171;31385 B11520.172;38809 B11520.214;38821 B11520.174;40909 B11520.175"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09501 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-7068881) 33554432, degreeTerms% "09501 1;09502 -1;18215 -1;20113 -2;21097 -1;27409 -2;28454 -2;31294 -2;31385 -2;31307 -1;38268 -2;38809 -1;24868 -1;28470 -4;31404 -2;37053 -2;38282 -2;38821 -4;40909 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09502 B11520.215;18215 B11520.192;20113 B11520.146;20113 B11520.177;21097 B11520.147;27409 B11520.216;28454 B11520.150;31294 B11520.179;31385 B11520.151;27409 B11520.194;31294 B11520.154;28454 B11520.181;31385 B11520.155;31307 B11520.207;38268 B11520.158;38268 B11520.217;38809 B11520.159;24868 B11520.196;28470 B11520.162;28470 B11520.185;31404 B11520.163;28470 B11520.197;37053 B11520.166;38282 B11520.187;38821 B11520.167;28470 B11520.198;38282 B11520.170;37053 B11520.218;38821 B11520.171;31404 B11520.210;38821 B11520.174;38821 B11520.191;40909 B11520.175"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows11632
end
