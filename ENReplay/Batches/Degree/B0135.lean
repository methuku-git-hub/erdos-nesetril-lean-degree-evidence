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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08640
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926
public import ENReplay.Keys.P014
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P038
public import ENReplay.Keys.P040
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P046
public import ENReplay.Keys.P048
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927
public import ENReplay.Keys.P041

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows08640

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07281 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (99303) 33554432, degreeTerms% "07281 1;07283 -1;18961 -1;19924 -1;20160 -1;20308 -1;23540 -1;23586 -1;23796 -1;23864 -1;27505 -2;27685 -2;28574 -2;28827 -2;32355 -2;32451 -2;32885 -2;33001 -2;33104 -1;35042 -1;35289 -1;35340 -1;35471 -1;35495 -1;35532 -1;35577 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07283 B08640.0;18961 B08640.1;19924 B08640.2;20160 B08640.3;20308 B08640.4;23540 B08640.5;23586 B08640.6;23796 B08640.7;23864 B08640.8;27505 B08640.9;27685 B08640.10;28574 B08640.11;28827 B08640.12;32355 B08640.13;32451 B08640.14;32885 B08640.15;33001 B08640.16;27505 B08640.17;27685 B08640.18;28574 B08640.19;28827 B08640.20;32355 B08640.21;32451 B08640.22;32885 B08640.23;33001 B08640.24;33104 B08640.25;35042 B08640.26;35289 B08640.27;35340 B08640.28;35471 B08640.29;35495 B08640.30;35532 B08640.31;35577 B08640.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (99303) 33554432, degreeTerms% "07281 1;07283 -1;18961 -1;19924 -1;20160 -1;20308 -1;23540 -1;23586 -1;23796 -1;23864 -1;27505 -2;27685 -2;28574 -2;28827 -2;32355 -2;32451 -2;32885 -2;33001 -2;33104 -1;35042 -1;35289 -1;35340 -1;35471 -1;35495 -1;35532 -1;35577 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07281 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-946391) 16777216, degreeTerms% "07281 1;07282 -1;22089 -1;24591 -1;25179 -1;25261 -1;27505 -2;27685 -2;28574 -2;28827 -2;32355 -1;32451 -1;32885 -1;33001 -1;23619 -1;32541 -1;34794 -1;34831 -1;33104 -2;35042 -2;35289 -2;35340 -2;35471 -1;35495 -1;35532 -1;35577 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07282 B08640.33;22089 B08640.34;24591 B08640.35;25179 B08640.36;25261 B08640.37;27505 B08640.9;27685 B08640.10;28574 B08640.11;28827 B08640.12;27505 B08640.38;27685 B08640.39;28574 B08640.40;28827 B08640.41;32355 B08640.13;32451 B08640.14;32885 B08640.15;33001 B08640.16;23619 B08640.42;32541 B08640.43;34794 B08640.44;34831 B08640.45;33104 B08640.25;35042 B08640.26;35289 B08640.27;35340 B08640.28;33104 B08640.46;35042 B08640.47;35289 B08640.48;35340 B08640.49;35471 B08640.29;35495 B08640.30;35532 B08640.31;35577 B08640.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-946391) 16777216, degreeTerms% "07281 1;07282 -1;22089 -1;24591 -1;25179 -1;25261 -1;27505 -2;27685 -2;28574 -2;28827 -2;32355 -1;32451 -1;32885 -1;33001 -1;23619 -1;32541 -1;34794 -1;34831 -1;33104 -2;35042 -2;35289 -2;35340 -2;35471 -1;35495 -1;35532 -1;35577 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07286 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-51649) 4194304, degreeTerms% "07286 1;07291 -1;16832 -1;17495 -1;19922 -2;20310 -2;23587 -1;23866 -1;24592 -1;25262 -1;27681 -2;28829 -2;32454 -1;33004 -1;24597 -1;25265 -1;27682 -2;28833 -2;32458 -1;33008 -1;32544 -1;34832 -1;35043 -2;35341 -2;35496 -1;35578 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07291 B08640.50;16832 B08640.51;17495 B08640.52;19922 B08640.2;20310 B08640.4;19922 B08640.53;20310 B08640.54;23587 B08640.6;23866 B08640.8;24592 B08640.35;25262 B08640.37;27681 B08640.10;28829 B08640.12;27681 B08640.39;28829 B08640.41;32454 B08640.14;33004 B08640.16;24597 B08640.55;25265 B08640.56;27682 B08640.18;28833 B08640.20;27682 B08640.57;28833 B08640.58;32458 B08640.22;33008 B08640.24;32544 B08640.43;34832 B08640.45;35043 B08640.26;35341 B08640.28;35043 B08640.47;35341 B08640.49;35496 B08640.30;35578 B08640.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07286 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-653451) 33554432, degreeTerms% "07286 1;07290 -1;17283 -1;17495 -1;20162 -2;20310 -2;23798 -1;23866 -1;25180 -1;25262 -1;28576 -2;28829 -2;32888 -1;33004 -1;25187 -1;25265 -1;28580 -2;28833 -2;32892 -1;33008 -1;34797 -1;34832 -1;35290 -2;35341 -2;35533 -1;35578 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07290 B08640.50;17283 B08640.59;17495 B08640.52;20162 B08640.3;20310 B08640.4;20162 B08640.60;20310 B08640.54;23798 B08640.7;23866 B08640.8;25180 B08640.36;25262 B08640.37;28576 B08640.11;28829 B08640.12;28576 B08640.40;28829 B08640.41;32888 B08640.15;33004 B08640.16;25187 B08640.61;25265 B08640.56;28580 B08640.19;28833 B08640.20;28580 B08640.62;28833 B08640.58;32892 B08640.23;33008 B08640.24;34797 B08640.44;34832 B08640.45;35290 B08640.27;35341 B08640.28;35290 B08640.48;35341 B08640.49;35533 B08640.31;35578 B08640.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07286 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1331707) 67108864, degreeTerms% "07286 1;07289 -1;18948 -1;19922 -1;20162 -1;20310 -1;23541 -1;23587 -1;23798 -1;23866 -1;27501 -1;27681 -1;28576 -1;28829 -1;32358 -1;32454 -1;32888 -1;33004 -1;27502 -1;27682 -1;28580 -1;28833 -1;32362 -1;32458 -1;32892 -1;33008 -1;33106 -1;35043 -1;35290 -1;35341 -1;35472 -1;35496 -1;35533 -1;35578 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07289 B08640.0;18948 B08640.1;19922 B08640.2;20162 B08640.3;20310 B08640.4;23541 B08640.5;23587 B08640.6;23798 B08640.7;23866 B08640.8;27501 B08640.9;27681 B08640.10;28576 B08640.11;28829 B08640.12;32358 B08640.13;32454 B08640.14;32888 B08640.15;33004 B08640.16;27502 B08640.17;27682 B08640.18;28580 B08640.19;28833 B08640.20;32362 B08640.21;32458 B08640.22;32892 B08640.23;33008 B08640.24;33106 B08640.25;35043 B08640.26;35290 B08640.27;35341 B08640.28;35472 B08640.29;35496 B08640.30;35533 B08640.31;35578 B08640.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1331707) 67108864, degreeTerms% "07286 1;07289 -1;18948 -1;19922 -1;20162 -1;20310 -1;23541 -1;23587 -1;23798 -1;23866 -1;27501 -1;27681 -1;28576 -1;28829 -1;32358 -1;32454 -1;32888 -1;33004 -1;27502 -1;27682 -1;28580 -1;28833 -1;32362 -1;32458 -1;32892 -1;33008 -1;33106 -1;35043 -1;35290 -1;35341 -1;35472 -1;35496 -1;35533 -1;35578 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07286 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-81699) 8388608, degreeTerms% "07286 1;07288 -1;22091 -1;24592 -1;25180 -1;25262 -1;27501 -2;27681 -2;28576 -2;28829 -2;32358 -1;32454 -1;32888 -1;33004 -1;23622 -1;32544 -1;34797 -1;34832 -1;33106 -2;35043 -2;35290 -2;35341 -2;35472 -1;35496 -1;35533 -1;35578 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07288 B08640.50;22091 B08640.34;24592 B08640.35;25180 B08640.36;25262 B08640.37;27501 B08640.9;27681 B08640.10;28576 B08640.11;28829 B08640.12;27501 B08640.38;27681 B08640.39;28576 B08640.40;28829 B08640.41;32358 B08640.13;32454 B08640.14;32888 B08640.15;33004 B08640.16;23622 B08640.42;32544 B08640.43;34797 B08640.44;34832 B08640.45;33106 B08640.25;35043 B08640.26;35290 B08640.27;35341 B08640.28;33106 B08640.46;35043 B08640.47;35290 B08640.48;35341 B08640.49;35472 B08640.29;35496 B08640.30;35533 B08640.31;35578 B08640.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07286 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1586179) 67108864, degreeTerms% "07286 1;07287 -1;22103 -1;24597 -1;25187 -1;25265 -1;27502 -2;27682 -2;28580 -2;28833 -2;32362 -1;32458 -1;32892 -1;33008 -1;23622 -1;32544 -1;34797 -1;34832 -1;33106 -2;35043 -2;35290 -2;35341 -2;35472 -1;35496 -1;35533 -1;35578 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07287 B08640.50;22103 B08640.63;24597 B08640.55;25187 B08640.61;25265 B08640.56;27502 B08640.17;27682 B08640.18;28580 B08640.19;28833 B08640.20;27502 B08640.64;27682 B08640.57;28580 B08640.62;28833 B08640.58;32362 B08640.21;32458 B08640.22;32892 B08640.23;33008 B08640.24;23622 B08640.42;32544 B08640.43;34797 B08640.44;34832 B08640.45;33106 B08640.25;35043 B08640.26;35290 B08640.27;35341 B08640.28;33106 B08640.46;35043 B08640.47;35290 B08640.48;35341 B08640.49;35472 B08640.29;35496 B08640.30;35533 B08640.31;35578 B08640.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07292 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-314259) 67108864, degreeTerms% "07292 1;07296 -1;16833 -1;17496 -1;19920 -2;20313 -2;23588 -1;23870 -1;24598 -2;25267 -2;27680 -4;28838 -4;32465 -2;33015 -2;32551 -1;34833 -1;35044 -2;35342 -2;35497 -1;35579 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07296 B08640.50;16833 B08640.51;17496 B08640.52;19920 B08640.2;20313 B08640.4;19920 B08640.53;20313 B08640.54;23588 B08640.6;23870 B08640.8;24598 B08640.35;25267 B08640.37;27680 B08640.10;28838 B08640.12;27680 B08640.39;28838 B08640.41;32465 B08640.14;33015 B08640.16;24598 B08640.55;25267 B08640.56;27680 B08640.18;28838 B08640.20;27680 B08640.57;28838 B08640.58;32465 B08640.22;33015 B08640.24;32551 B08640.43;34833 B08640.45;35044 B08640.26;35342 B08640.28;35044 B08640.47;35342 B08640.49;35497 B08640.30;35579 B08640.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07292 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2517) 8388608, degreeTerms% "07292 1;07295 -1;17295 -1;17496 -1;20165 -2;20313 -2;23802 -1;23870 -1;25189 -2;25267 -2;28585 -4;28838 -4;32899 -2;33015 -2;34798 -1;34833 -1;35291 -2;35342 -2;35534 -1;35579 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07295 B08640.50;17295 B08640.59;17496 B08640.52;20165 B08640.3;20313 B08640.4;20165 B08640.60;20313 B08640.54;23802 B08640.7;23870 B08640.8;25189 B08640.36;25267 B08640.37;28585 B08640.11;28838 B08640.12;28585 B08640.40;28838 B08640.41;32899 B08640.15;33015 B08640.16;25189 B08640.61;25267 B08640.56;28585 B08640.19;28838 B08640.20;28585 B08640.62;28838 B08640.58;32899 B08640.23;33015 B08640.24;34798 B08640.44;34833 B08640.45;35291 B08640.27;35342 B08640.28;35291 B08640.48;35342 B08640.49;35534 B08640.31;35579 B08640.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07292 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (111357) 33554432, degreeTerms% "07292 1;07294 -1;18944 -1;19920 -1;20165 -1;20313 -1;23543 -1;23588 -1;23802 -1;23870 -1;27500 -2;27680 -2;28585 -2;28838 -2;32369 -2;32465 -2;32899 -2;33015 -2;33113 -1;35044 -1;35291 -1;35342 -1;35473 -1;35497 -1;35534 -1;35579 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07294 B08640.0;18944 B08640.1;19920 B08640.2;20165 B08640.3;20313 B08640.4;23543 B08640.5;23588 B08640.6;23802 B08640.7;23870 B08640.8;27500 B08640.9;27680 B08640.10;28585 B08640.11;28838 B08640.12;32369 B08640.13;32465 B08640.14;32899 B08640.15;33015 B08640.16;27500 B08640.17;27680 B08640.18;28585 B08640.19;28838 B08640.20;32369 B08640.21;32465 B08640.22;32899 B08640.23;33015 B08640.24;33113 B08640.25;35044 B08640.26;35291 B08640.27;35342 B08640.28;35473 B08640.29;35497 B08640.30;35534 B08640.31;35579 B08640.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (111357) 33554432, degreeTerms% "07292 1;07294 -1;18944 -1;19920 -1;20165 -1;20313 -1;23543 -1;23588 -1;23802 -1;23870 -1;27500 -2;27680 -2;28585 -2;28838 -2;32369 -2;32465 -2;32899 -2;33015 -2;33113 -1;35044 -1;35291 -1;35342 -1;35473 -1;35497 -1;35534 -1;35579 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07292 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-31407) 2097152, degreeTerms% "07292 1;07293 -1;22107 -1;24598 -1;25189 -1;25267 -1;27500 -2;27680 -2;28585 -2;28838 -2;32369 -1;32465 -1;32899 -1;33015 -1;23626 -1;32551 -1;34798 -1;34833 -1;33113 -2;35044 -2;35291 -2;35342 -2;35473 -1;35497 -1;35534 -1;35579 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07293 B08640.33;22107 B08640.34;24598 B08640.35;25189 B08640.36;25267 B08640.37;27500 B08640.9;27680 B08640.10;28585 B08640.11;28838 B08640.12;27500 B08640.38;27680 B08640.39;28585 B08640.40;28838 B08640.41;32369 B08640.13;32465 B08640.14;32899 B08640.15;33015 B08640.16;23626 B08640.42;32551 B08640.43;34798 B08640.44;34833 B08640.45;33113 B08640.25;35044 B08640.26;35291 B08640.27;35342 B08640.28;33113 B08640.46;35044 B08640.47;35291 B08640.48;35342 B08640.49;35473 B08640.29;35497 B08640.30;35534 B08640.31;35579 B08640.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-31407) 2097152, degreeTerms% "07292 1;07293 -1;22107 -1;24598 -1;25189 -1;25267 -1;27500 -2;27680 -2;28585 -2;28838 -2;32369 -1;32465 -1;32899 -1;33015 -1;23626 -1;32551 -1;34798 -1;34833 -1;33113 -2;35044 -2;35291 -2;35342 -2;35473 -1;35497 -1;35534 -1;35579 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows08640
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08656

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07297 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1307307) 67108864, degreeTerms% "07297 1;07301 -1;16834 -1;17497 -1;19925 -2;20314 -2;23590 -1;23871 -1;24599 -2;25270 -2;27690 -4;28841 -4;32466 -2;33016 -2;34700 -1;34834 -1;35096 -2;35404 -2;35543 -1;35613 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07301 B08640.65;16834 B08640.66;17497 B08640.67;19925 B08640.68;20314 B08640.69;19925 B08640.70;20314 B08640.71;23590 B08640.72;23871 B08640.73;24599 B08640.74;25270 B08640.75;27690 B08640.76;28841 B08640.77;27690 B08640.78;28841 B08640.79;32466 B08640.80;33016 B08640.81;24599 B08640.82;25270 B08640.83;27690 B08640.84;28841 B08640.85;27690 B08640.86;28841 B08640.87;32466 B08640.88;33016 B08640.89;34700 B08640.90;34834 B08640.91;35096 B08640.92;35404 B08640.93;35096 B08640.94;35404 B08640.95;35543 B08640.96;35613 B08640.97"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07297 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (5911) 33554432, degreeTerms% "07297 1;07300 -1;17296 -1;17497 -1;20166 -2;20314 -2;23803 -1;23871 -1;25192 -2;25270 -2;28588 -4;28841 -4;32900 -2;33016 -2;34799 -1;34834 -1;35343 -2;35404 -2;35580 -1;35613 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07300 B08640.65;17296 B08640.98;17497 B08640.67;20166 B08640.99;20314 B08640.69;20166 B08640.100;20314 B08640.71;23803 B08640.101;23871 B08640.73;25192 B08640.102;25270 B08640.75;28588 B08640.103;28841 B08640.77;28588 B08640.104;28841 B08640.79;32900 B08640.105;33016 B08640.81;25192 B08640.106;25270 B08640.83;28588 B08640.107;28841 B08640.85;28588 B08640.108;28841 B08640.87;32900 B08640.109;33016 B08640.89;34799 B08640.110;34834 B08640.91;35343 B08640.111;35404 B08640.93;35343 B08640.112;35404 B08640.95;35580 B08640.113;35613 B08640.97"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07297 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-544297) 67108864, degreeTerms% "07297 1;07299 -1;19422 -1;19925 -1;20166 -1;20314 -1;23547 -1;23590 -1;23803 -1;23871 -1;27565 -2;27690 -2;28588 -2;28841 -2;32370 -2;32466 -2;32900 -2;33016 -2;35045 -1;35096 -1;35343 -1;35404 -1;35498 -1;35543 -1;35580 -1;35613 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07299 B08640.114;19422 B08640.115;19925 B08640.68;20166 B08640.99;20314 B08640.69;23547 B08640.116;23590 B08640.72;23803 B08640.101;23871 B08640.73;27565 B08640.117;27690 B08640.76;28588 B08640.103;28841 B08640.77;32370 B08640.118;32466 B08640.80;32900 B08640.105;33016 B08640.81;27565 B08640.119;27690 B08640.84;28588 B08640.107;28841 B08640.85;32370 B08640.120;32466 B08640.88;32900 B08640.109;33016 B08640.89;35045 B08640.121;35096 B08640.92;35343 B08640.111;35404 B08640.93;35498 B08640.122;35543 B08640.96;35580 B08640.113;35613 B08640.97"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-544297) 67108864, degreeTerms% "07297 1;07299 -1;19422 -1;19925 -1;20166 -1;20314 -1;23547 -1;23590 -1;23803 -1;23871 -1;27565 -2;27690 -2;28588 -2;28841 -2;32370 -2;32466 -2;32900 -2;33016 -2;35045 -1;35096 -1;35343 -1;35404 -1;35498 -1;35543 -1;35580 -1;35613 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07297 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-959437) 67108864, degreeTerms% "07297 1;07298 -1;24196 -1;24599 -1;25192 -1;25270 -1;27565 -2;27690 -2;28588 -2;28841 -2;32370 -1;32466 -1;32900 -1;33016 -1;32549 -1;34700 -1;34799 -1;34834 -1;35045 -2;35096 -2;35343 -2;35404 -2;35498 -1;35543 -1;35580 -1;35613 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07298 B08640.123;24196 B08640.124;24599 B08640.74;25192 B08640.102;25270 B08640.75;27565 B08640.117;27690 B08640.76;28588 B08640.103;28841 B08640.77;27565 B08640.125;27690 B08640.78;28588 B08640.104;28841 B08640.79;32370 B08640.118;32466 B08640.80;32900 B08640.105;33016 B08640.81;32549 B08640.126;34700 B08640.90;34799 B08640.110;34834 B08640.91;35045 B08640.121;35096 B08640.92;35343 B08640.111;35404 B08640.93;35045 B08640.127;35096 B08640.94;35343 B08640.112;35404 B08640.95;35498 B08640.122;35543 B08640.96;35580 B08640.113;35613 B08640.97"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-959437) 67108864, degreeTerms% "07297 1;07298 -1;24196 -1;24599 -1;25192 -1;25270 -1;27565 -2;27690 -2;28588 -2;28841 -2;32370 -1;32466 -1;32900 -1;33016 -1;32549 -1;34700 -1;34799 -1;34834 -1;35045 -2;35096 -2;35343 -2;35404 -2;35498 -1;35543 -1;35580 -1;35613 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07302 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-178627) 16777216, degreeTerms% "07302 1;07307 -1;16835 -1;17498 -1;19926 -1;20315 -1;19927 -1;20317 -1;23591 -1;23873 -1;24601 -2;25271 -2;27691 -2;28842 -2;27694 -2;28845 -2;32468 -2;33018 -2;34702 -1;34836 -1;35097 -1;35405 -1;35098 -1;35406 -1;35544 -1;35614 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07307 B08640.65;16835 B08640.66;17498 B08640.67;19926 B08640.68;20315 B08640.69;19927 B08640.70;20317 B08640.71;23591 B08640.72;23873 B08640.73;24601 B08640.74;25271 B08640.75;27691 B08640.76;28842 B08640.77;27694 B08640.78;28845 B08640.79;32468 B08640.80;33018 B08640.81;24601 B08640.82;25271 B08640.83;27691 B08640.84;28842 B08640.85;27694 B08640.86;28845 B08640.87;32468 B08640.88;33018 B08640.89;34702 B08640.90;34836 B08640.91;35097 B08640.92;35405 B08640.93;35098 B08640.94;35406 B08640.95;35544 B08640.96;35614 B08640.97"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07302 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (69033) 67108864, degreeTerms% "07302 1;07306 -1;17299 -1;17498 -1;20167 -1;20315 -1;20168 -1;20317 -1;23804 -1;23873 -1;25193 -2;25271 -2;28589 -2;28842 -2;28591 -2;28845 -2;32901 -2;33018 -2;34800 -1;34836 -1;35344 -1;35405 -1;35345 -1;35406 -1;35581 -1;35614 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07306 B08640.65;17299 B08640.98;17498 B08640.67;20167 B08640.99;20315 B08640.69;20168 B08640.100;20317 B08640.71;23804 B08640.101;23873 B08640.73;25193 B08640.102;25271 B08640.75;28589 B08640.103;28842 B08640.77;28591 B08640.104;28845 B08640.79;32901 B08640.105;33018 B08640.81;25193 B08640.106;25271 B08640.83;28589 B08640.107;28842 B08640.85;28591 B08640.108;28845 B08640.87;32901 B08640.109;33018 B08640.89;34800 B08640.110;34836 B08640.91;35344 B08640.111;35405 B08640.93;35345 B08640.112;35406 B08640.95;35581 B08640.113;35614 B08640.97"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07302 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-526077) 33554432, degreeTerms% "07302 1;07305 -1;19407 -1;19926 -1;20167 -1;20315 -1;23548 -1;23591 -1;23804 -1;23873 -1;27556 -2;27691 -2;28589 -2;28842 -2;32371 -2;32468 -2;32901 -2;33018 -2;35046 -1;35097 -1;35344 -1;35405 -1;35499 -1;35544 -1;35581 -1;35614 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07305 B08640.65;19407 B08640.115;19926 B08640.68;20167 B08640.99;20315 B08640.69;23548 B08640.116;23591 B08640.72;23804 B08640.101;23873 B08640.73;27556 B08640.117;27691 B08640.76;28589 B08640.103;28842 B08640.77;32371 B08640.118;32468 B08640.80;32901 B08640.105;33018 B08640.81;27556 B08640.119;27691 B08640.84;28589 B08640.107;28842 B08640.85;32371 B08640.120;32468 B08640.88;32901 B08640.109;33018 B08640.89;35046 B08640.121;35097 B08640.92;35344 B08640.111;35405 B08640.93;35499 B08640.122;35544 B08640.96;35581 B08640.113;35614 B08640.97"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07302 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-194995) 16777216, degreeTerms% "07302 1;07304 -1;19424 -1;19927 -1;20168 -1;20317 -1;23548 -1;23591 -1;23804 -1;23873 -1;27568 -2;27694 -2;28591 -2;28845 -2;32371 -2;32468 -2;32901 -2;33018 -2;35047 -1;35098 -1;35345 -1;35406 -1;35499 -1;35544 -1;35581 -1;35614 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07304 B08640.65;19424 B08640.128;19927 B08640.70;20168 B08640.100;20317 B08640.71;23548 B08640.116;23591 B08640.72;23804 B08640.101;23873 B08640.73;27568 B08640.125;27694 B08640.78;28591 B08640.104;28845 B08640.79;32371 B08640.118;32468 B08640.80;32901 B08640.105;33018 B08640.81;27568 B08640.129;27694 B08640.86;28591 B08640.108;28845 B08640.87;32371 B08640.120;32468 B08640.88;32901 B08640.109;33018 B08640.89;35047 B08640.127;35098 B08640.94;35345 B08640.112;35406 B08640.95;35499 B08640.122;35544 B08640.96;35581 B08640.113;35614 B08640.97"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07302 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-191469) 16777216, degreeTerms% "07302 1;07303 -1;24197 -1;24601 -1;25193 -1;25271 -1;27556 -1;27691 -1;28589 -1;28842 -1;27568 -1;27694 -1;28591 -1;28845 -1;32371 -1;32468 -1;32901 -1;33018 -1;32547 -1;34702 -1;34800 -1;34836 -1;35046 -1;35097 -1;35344 -1;35405 -1;35047 -1;35098 -1;35345 -1;35406 -1;35499 -1;35544 -1;35581 -1;35614 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07303 B08640.123;24197 B08640.124;24601 B08640.74;25193 B08640.102;25271 B08640.75;27556 B08640.117;27691 B08640.76;28589 B08640.103;28842 B08640.77;27568 B08640.125;27694 B08640.78;28591 B08640.104;28845 B08640.79;32371 B08640.118;32468 B08640.80;32901 B08640.105;33018 B08640.81;32547 B08640.126;34702 B08640.90;34800 B08640.110;34836 B08640.91;35046 B08640.121;35097 B08640.92;35344 B08640.111;35405 B08640.93;35047 B08640.127;35098 B08640.94;35345 B08640.112;35406 B08640.95;35499 B08640.122;35544 B08640.96;35581 B08640.113;35614 B08640.97"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-191469) 16777216, degreeTerms% "07302 1;07303 -1;24197 -1;24601 -1;25193 -1;25271 -1;27556 -1;27691 -1;28589 -1;28842 -1;27568 -1;27694 -1;28591 -1;28845 -1;32371 -1;32468 -1;32901 -1;33018 -1;32547 -1;34702 -1;34800 -1;34836 -1;35046 -1;35097 -1;35344 -1;35405 -1;35047 -1;35098 -1;35345 -1;35406 -1;35499 -1;35544 -1;35581 -1;35614 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07308 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-764719) 33554432, degreeTerms% "07308 1;07313 -1;16836 -1;17499 -1;19928 -2;20318 -2;23592 -1;23874 -1;24600 -1;25272 -1;27693 -2;28844 -2;32469 -1;33019 -1;24603 -1;25273 -1;27695 -2;28846 -2;32470 -1;33020 -1;34703 -1;34837 -1;35099 -2;35407 -2;35545 -1;35615 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07313 B08640.65;16836 B08640.66;17499 B08640.67;19928 B08640.68;20318 B08640.69;19928 B08640.70;20318 B08640.71;23592 B08640.72;23874 B08640.73;24600 B08640.74;25272 B08640.75;27693 B08640.76;28844 B08640.77;27693 B08640.78;28844 B08640.79;32469 B08640.80;33019 B08640.81;24603 B08640.82;25273 B08640.83;27695 B08640.84;28846 B08640.85;27695 B08640.86;28846 B08640.87;32470 B08640.88;33020 B08640.89;34703 B08640.130;34837 B08640.91;35099 B08640.92;35407 B08640.93;35099 B08640.94;35407 B08640.95;35545 B08640.96;35615 B08640.97"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07308 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-770419) 67108864, degreeTerms% "07308 1;07312 -1;17300 -1;17499 -1;20169 -2;20318 -2;23805 -1;23874 -1;25194 -1;25272 -1;28590 -2;28844 -2;32902 -1;33019 -1;25195 -1;25273 -1;28592 -2;28846 -2;32903 -1;33020 -1;34801 -1;34837 -1;35346 -2;35407 -2;35582 -1;35615 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07312 B08640.65;17300 B08640.98;17499 B08640.67;20169 B08640.99;20318 B08640.69;20169 B08640.100;20318 B08640.71;23805 B08640.101;23874 B08640.73;25194 B08640.102;25272 B08640.75;28590 B08640.103;28844 B08640.77;28590 B08640.104;28844 B08640.79;32902 B08640.105;33019 B08640.81;25195 B08640.106;25273 B08640.83;28592 B08640.107;28846 B08640.85;28592 B08640.108;28846 B08640.87;32903 B08640.109;33020 B08640.89;34801 B08640.110;34837 B08640.91;35346 B08640.111;35407 B08640.93;35346 B08640.112;35407 B08640.95;35582 B08640.113;35615 B08640.97"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07308 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-939163) 67108864, degreeTerms% "07308 1;07311 -1;19423 -1;19928 -1;20169 -1;20318 -1;23549 -1;23592 -1;23805 -1;23874 -1;27566 -1;27693 -1;28590 -1;28844 -1;32372 -1;32469 -1;32902 -1;33019 -1;27567 -1;27695 -1;28592 -1;28846 -1;32373 -1;32470 -1;32903 -1;33020 -1;35048 -1;35099 -1;35346 -1;35407 -1;35500 -1;35545 -1;35582 -1;35615 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07311 B08640.114;19423 B08640.115;19928 B08640.68;20169 B08640.99;20318 B08640.69;23549 B08640.116;23592 B08640.72;23805 B08640.101;23874 B08640.73;27566 B08640.117;27693 B08640.76;28590 B08640.103;28844 B08640.77;32372 B08640.118;32469 B08640.80;32902 B08640.105;33019 B08640.81;27567 B08640.119;27695 B08640.84;28592 B08640.107;28846 B08640.85;32373 B08640.120;32470 B08640.88;32903 B08640.109;33020 B08640.89;35048 B08640.121;35099 B08640.92;35346 B08640.111;35407 B08640.93;35500 B08640.122;35545 B08640.96;35582 B08640.113;35615 B08640.97"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-939163) 67108864, degreeTerms% "07308 1;07311 -1;19423 -1;19928 -1;20169 -1;20318 -1;23549 -1;23592 -1;23805 -1;23874 -1;27566 -1;27693 -1;28590 -1;28844 -1;32372 -1;32469 -1;32902 -1;33019 -1;27567 -1;27695 -1;28592 -1;28846 -1;32373 -1;32470 -1;32903 -1;33020 -1;35048 -1;35099 -1;35346 -1;35407 -1;35500 -1;35545 -1;35582 -1;35615 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows08656
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08672

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07308 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1456107) 67108864, degreeTerms% "07308 1;07310 -1;24178 -1;24600 -1;25194 -1;25272 -1;27566 -2;27693 -2;28590 -2;28844 -2;32372 -1;32469 -1;32902 -1;33019 -1;32531 -1;34703 -1;34801 -1;34837 -1;35048 -2;35099 -2;35346 -2;35407 -2;35500 -1;35545 -1;35582 -1;35615 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07310 B08640.65;24178 B08640.124;24600 B08640.74;25194 B08640.102;25272 B08640.75;27566 B08640.117;27693 B08640.76;28590 B08640.103;28844 B08640.77;27566 B08640.125;27693 B08640.78;28590 B08640.104;28844 B08640.79;32372 B08640.118;32469 B08640.80;32902 B08640.105;33019 B08640.81;32531 B08640.126;34703 B08640.130;34801 B08640.110;34837 B08640.91;35048 B08640.121;35099 B08640.92;35346 B08640.111;35407 B08640.93;35048 B08640.127;35099 B08640.94;35346 B08640.112;35407 B08640.95;35500 B08640.122;35545 B08640.96;35582 B08640.113;35615 B08640.97"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07308 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-341449) 67108864, degreeTerms% "07308 1;07309 -1;24198 -1;24603 -1;25195 -1;25273 -1;27567 -2;27695 -2;28592 -2;28846 -2;32373 -1;32470 -1;32903 -1;33020 -1;32531 -1;34703 -1;34801 -1;34837 -1;35048 -2;35099 -2;35346 -2;35407 -2;35500 -1;35545 -1;35582 -1;35615 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07309 B08640.65;24198 B08640.131;24603 B08640.82;25195 B08640.106;25273 B08640.83;27567 B08640.119;27695 B08640.84;28592 B08640.107;28846 B08640.85;27567 B08640.129;27695 B08640.86;28592 B08640.108;28846 B08640.87;32373 B08640.120;32470 B08640.88;32903 B08640.109;33020 B08640.89;32531 B08640.126;34703 B08640.130;34801 B08640.110;34837 B08640.91;35048 B08640.121;35099 B08640.92;35346 B08640.111;35407 B08640.93;35048 B08640.127;35099 B08640.94;35346 B08640.112;35407 B08640.95;35500 B08640.122;35545 B08640.96;35582 B08640.113;35615 B08640.97"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07314 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-524181) 33554432, degreeTerms% "07314 1;07319 -1;16838 -1;17500 -1;19929 -2;20320 -2;23593 -1;23876 -1;24604 -1;25274 -1;27696 -2;28848 -2;32471 -1;33022 -1;24605 -1;25275 -1;27697 -2;28849 -2;32472 -1;33023 -1;34704 -1;34839 -1;35102 -2;35411 -2;35548 -1;35619 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07319 B08640.65;16838 B08640.66;17500 B08640.67;19929 B08640.68;20320 B08640.69;19929 B08640.70;20320 B08640.71;23593 B08640.72;23876 B08640.73;24604 B08640.74;25274 B08640.75;27696 B08640.76;28848 B08640.77;27696 B08640.78;28848 B08640.79;32471 B08640.80;33022 B08640.81;24605 B08640.82;25275 B08640.83;27697 B08640.84;28849 B08640.85;27697 B08640.86;28849 B08640.87;32472 B08640.88;33023 B08640.89;34704 B08640.90;34839 B08640.91;35102 B08640.92;35411 B08640.93;35102 B08640.94;35411 B08640.95;35548 B08640.96;35619 B08640.97"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07314 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-4795) 2097152, degreeTerms% "07314 1;07318 -1;17297 -1;17500 -1;20171 -2;20320 -2;23807 -1;23876 -1;25196 -1;25274 -1;28594 -2;28848 -2;32905 -1;33022 -1;25198 -1;25275 -1;28595 -2;28849 -2;32906 -1;33023 -1;34803 -1;34839 -1;35350 -2;35411 -2;35586 -1;35619 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07318 B08640.65;17297 B08640.98;17500 B08640.67;20171 B08640.99;20320 B08640.69;20171 B08640.100;20320 B08640.71;23807 B08640.101;23876 B08640.73;25196 B08640.102;25274 B08640.75;28594 B08640.103;28848 B08640.77;28594 B08640.104;28848 B08640.79;32905 B08640.105;33022 B08640.81;25198 B08640.106;25275 B08640.83;28595 B08640.107;28849 B08640.85;28595 B08640.108;28849 B08640.87;32906 B08640.109;33023 B08640.89;34803 B08640.110;34839 B08640.91;35350 B08640.111;35411 B08640.93;35350 B08640.112;35411 B08640.95;35586 B08640.113;35619 B08640.97"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07314 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-160713) 33554432, degreeTerms% "07314 1;07317 -1;19425 -1;19929 -1;20171 -1;20320 -1;23550 -1;23593 -1;23807 -1;23876 -1;27571 -1;27696 -1;28594 -1;28848 -1;32374 -1;32471 -1;32905 -1;33022 -1;27572 -1;27697 -1;28595 -1;28849 -1;32375 -1;32472 -1;32906 -1;33023 -1;35051 -1;35102 -1;35350 -1;35411 -1;35503 -1;35548 -1;35586 -1;35619 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07317 B08640.114;19425 B08640.115;19929 B08640.68;20171 B08640.99;20320 B08640.69;23550 B08640.116;23593 B08640.72;23807 B08640.101;23876 B08640.73;27571 B08640.117;27696 B08640.76;28594 B08640.103;28848 B08640.77;32374 B08640.118;32471 B08640.80;32905 B08640.105;33022 B08640.81;27572 B08640.119;27697 B08640.84;28595 B08640.107;28849 B08640.85;32375 B08640.120;32472 B08640.88;32906 B08640.109;33023 B08640.89;35051 B08640.121;35102 B08640.92;35350 B08640.111;35411 B08640.93;35503 B08640.122;35548 B08640.96;35586 B08640.113;35619 B08640.97"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-160713) 33554432, degreeTerms% "07314 1;07317 -1;19425 -1;19929 -1;20171 -1;20320 -1;23550 -1;23593 -1;23807 -1;23876 -1;27571 -1;27696 -1;28594 -1;28848 -1;32374 -1;32471 -1;32905 -1;33022 -1;27572 -1;27697 -1;28595 -1;28849 -1;32375 -1;32472 -1;32906 -1;33023 -1;35051 -1;35102 -1;35350 -1;35411 -1;35503 -1;35548 -1;35586 -1;35619 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07314 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (556287) 67108864, degreeTerms% "07314 1;07316 -1;24185 -1;24604 -1;25196 -1;25274 -1;27571 -2;27696 -2;28594 -2;28848 -2;32374 -1;32471 -1;32905 -1;33022 -1;32538 -1;34704 -1;34803 -1;34839 -1;35051 -2;35102 -2;35350 -2;35411 -2;35503 -1;35548 -1;35586 -1;35619 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07316 B08640.65;24185 B08640.124;24604 B08640.74;25196 B08640.102;25274 B08640.75;27571 B08640.117;27696 B08640.76;28594 B08640.103;28848 B08640.77;27571 B08640.125;27696 B08640.78;28594 B08640.104;28848 B08640.79;32374 B08640.118;32471 B08640.80;32905 B08640.105;33022 B08640.81;32538 B08640.126;34704 B08640.90;34803 B08640.110;34839 B08640.91;35051 B08640.121;35102 B08640.92;35350 B08640.111;35411 B08640.93;35051 B08640.127;35102 B08640.94;35350 B08640.112;35411 B08640.95;35503 B08640.122;35548 B08640.96;35586 B08640.113;35619 B08640.97"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07314 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-139571) 16777216, degreeTerms% "07314 1;07315 -1;24199 -1;24605 -1;25198 -1;25275 -1;27572 -2;27697 -2;28595 -2;28849 -2;32375 -1;32472 -1;32906 -1;33023 -1;32538 -1;34704 -1;34803 -1;34839 -1;35051 -2;35102 -2;35350 -2;35411 -2;35503 -1;35548 -1;35586 -1;35619 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07315 B08640.65;24199 B08640.131;24605 B08640.82;25198 B08640.106;25275 B08640.83;27572 B08640.119;27697 B08640.84;28595 B08640.107;28849 B08640.85;27572 B08640.129;27697 B08640.86;28595 B08640.108;28849 B08640.87;32375 B08640.120;32472 B08640.88;32906 B08640.109;33023 B08640.89;32538 B08640.126;34704 B08640.90;34803 B08640.110;34839 B08640.91;35051 B08640.121;35102 B08640.92;35350 B08640.111;35411 B08640.93;35051 B08640.127;35102 B08640.94;35350 B08640.112;35411 B08640.95;35503 B08640.122;35548 B08640.96;35586 B08640.113;35619 B08640.97"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07320 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1220755) 67108864, degreeTerms% "07320 1;07324 -1;16839 -1;17501 -1;19930 -2;20322 -2;23594 -1;23878 -1;24607 -2;25276 -2;27699 -4;28851 -4;32475 -2;33026 -2;34706 -1;34841 -1;35103 -2;35412 -2;35549 -1;35620 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07324 B08640.65;16839 B08640.66;17501 B08640.67;19930 B08640.68;20322 B08640.69;19930 B08640.70;20322 B08640.71;23594 B08640.72;23878 B08640.73;24607 B08640.74;25276 B08640.75;27699 B08640.76;28851 B08640.77;27699 B08640.78;28851 B08640.79;32475 B08640.80;33026 B08640.81;24607 B08640.82;25276 B08640.83;27699 B08640.84;28851 B08640.85;27699 B08640.86;28851 B08640.87;32475 B08640.88;33026 B08640.89;34706 B08640.90;34841 B08640.91;35103 B08640.92;35412 B08640.93;35103 B08640.94;35412 B08640.95;35549 B08640.96;35620 B08640.97"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07320 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (186103) 67108864, degreeTerms% "07320 1;07323 -1;17301 -1;17501 -1;20173 -2;20322 -2;23809 -1;23878 -1;25199 -2;25276 -2;28597 -4;28851 -4;32909 -2;33026 -2;34805 -1;34841 -1;35351 -2;35412 -2;35587 -1;35620 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07323 B08640.65;17301 B08640.98;17501 B08640.67;20173 B08640.99;20322 B08640.69;20173 B08640.100;20322 B08640.71;23809 B08640.101;23878 B08640.73;25199 B08640.102;25276 B08640.75;28597 B08640.103;28851 B08640.77;28597 B08640.104;28851 B08640.79;32909 B08640.105;33026 B08640.81;25199 B08640.106;25276 B08640.83;28597 B08640.107;28851 B08640.85;28597 B08640.108;28851 B08640.87;32909 B08640.109;33026 B08640.89;34805 B08640.110;34841 B08640.91;35351 B08640.111;35412 B08640.93;35351 B08640.112;35412 B08640.95;35587 B08640.113;35620 B08640.97"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07320 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-185513) 33554432, degreeTerms% "07320 1;07322 -1;19413 -1;19930 -1;20173 -1;20322 -1;23551 -1;23594 -1;23809 -1;23878 -1;27570 -2;27699 -2;28597 -2;28851 -2;32378 -2;32475 -2;32909 -2;33026 -2;35052 -1;35103 -1;35351 -1;35412 -1;35504 -1;35549 -1;35587 -1;35620 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07322 B08640.114;19413 B08640.115;19930 B08640.68;20173 B08640.99;20322 B08640.69;23551 B08640.116;23594 B08640.72;23809 B08640.101;23878 B08640.73;27570 B08640.117;27699 B08640.76;28597 B08640.103;28851 B08640.77;32378 B08640.118;32475 B08640.80;32909 B08640.105;33026 B08640.81;27570 B08640.119;27699 B08640.84;28597 B08640.107;28851 B08640.85;32378 B08640.120;32475 B08640.88;32909 B08640.109;33026 B08640.89;35052 B08640.121;35103 B08640.92;35351 B08640.111;35412 B08640.93;35504 B08640.122;35549 B08640.96;35587 B08640.113;35620 B08640.97"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-185513) 33554432, degreeTerms% "07320 1;07322 -1;19413 -1;19930 -1;20173 -1;20322 -1;23551 -1;23594 -1;23809 -1;23878 -1;27570 -2;27699 -2;28597 -2;28851 -2;32378 -2;32475 -2;32909 -2;33026 -2;35052 -1;35103 -1;35351 -1;35412 -1;35504 -1;35549 -1;35587 -1;35620 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07320 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-221707) 67108864, degreeTerms% "07320 1;07321 -1;24200 -1;24607 -1;25199 -1;25276 -1;27570 -2;27699 -2;28597 -2;28851 -2;32378 -1;32475 -1;32909 -1;33026 -1;32550 -1;34706 -1;34805 -1;34841 -1;35052 -2;35103 -2;35351 -2;35412 -2;35504 -1;35549 -1;35587 -1;35620 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07321 B08640.123;24200 B08640.124;24607 B08640.74;25199 B08640.102;25276 B08640.75;27570 B08640.117;27699 B08640.76;28597 B08640.103;28851 B08640.77;27570 B08640.125;27699 B08640.78;28597 B08640.104;28851 B08640.79;32378 B08640.118;32475 B08640.80;32909 B08640.105;33026 B08640.81;32550 B08640.126;34706 B08640.90;34805 B08640.110;34841 B08640.91;35052 B08640.121;35103 B08640.92;35351 B08640.111;35412 B08640.93;35052 B08640.127;35103 B08640.94;35351 B08640.112;35412 B08640.95;35504 B08640.122;35549 B08640.96;35587 B08640.113;35620 B08640.97"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-221707) 67108864, degreeTerms% "07320 1;07321 -1;24200 -1;24607 -1;25199 -1;25276 -1;27570 -2;27699 -2;28597 -2;28851 -2;32378 -1;32475 -1;32909 -1;33026 -1;32550 -1;34706 -1;34805 -1;34841 -1;35052 -2;35103 -2;35351 -2;35412 -2;35504 -1;35549 -1;35587 -1;35620 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07325 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1335479) 67108864, degreeTerms% "07325 1;07330 -1;16840 -1;17502 -1;19925 -1;20323 -1;19931 -1;20338 -1;23595 -1;23886 -1;24608 -2;25278 -2;27690 -2;28853 -2;27710 -2;28883 -2;32485 -2;33037 -2;34707 -1;34842 -1;35104 -1;35413 -1;35111 -1;35421 -1;35550 -1;35621 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07330 B08640.65;16840 B08640.66;17502 B08640.67;19925 B08640.132;20323 B08640.69;19931 B08640.70;20338 B08640.71;23595 B08640.72;23886 B08640.73;24608 B08640.74;25278 B08640.75;27690 B08640.133;28853 B08640.77;27710 B08640.78;28883 B08640.79;32485 B08640.80;33037 B08640.81;24608 B08640.82;25278 B08640.83;27690 B08640.134;28853 B08640.85;27710 B08640.86;28883 B08640.87;32485 B08640.88;33037 B08640.89;34707 B08640.130;34842 B08640.91;35104 B08640.92;35413 B08640.93;35111 B08640.94;35421 B08640.95;35550 B08640.96;35621 B08640.97"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07325 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-402641) 16777216, degreeTerms% "07325 1;07329 -1;17313 -1;17502 -1;20174 -1;20323 -1;20181 -1;20338 -1;23810 -1;23886 -1;25201 -2;25278 -2;28599 -2;28853 -2;28618 -2;28883 -2;32910 -2;33037 -2;34806 -1;34842 -1;35352 -1;35413 -1;35360 -1;35421 -1;35588 -1;35621 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07329 B08640.65;17313 B08640.98;17502 B08640.67;20174 B08640.99;20323 B08640.69;20181 B08640.100;20338 B08640.71;23810 B08640.101;23886 B08640.73;25201 B08640.102;25278 B08640.75;28599 B08640.103;28853 B08640.77;28618 B08640.104;28883 B08640.79;32910 B08640.105;33037 B08640.81;25201 B08640.106;25278 B08640.83;28599 B08640.107;28853 B08640.85;28618 B08640.108;28883 B08640.87;32910 B08640.109;33037 B08640.89;34806 B08640.110;34842 B08640.91;35352 B08640.111;35413 B08640.93;35360 B08640.112;35421 B08640.95;35588 B08640.113;35621 B08640.97"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08672
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08688

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07325 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1567141) 67108864, degreeTerms% "07325 1;07328 -1;19404 -1;19925 -1;20174 -1;20323 -1;23553 -1;23595 -1;23810 -1;23886 -1;27555 -2;27690 -2;28599 -2;28853 -2;32379 -2;32485 -2;32910 -2;33037 -2;35053 -1;35104 -1;35352 -1;35413 -1;35505 -1;35550 -1;35588 -1;35621 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07328 B08640.65;19404 B08640.115;19925 B08640.132;20174 B08640.99;20323 B08640.69;23553 B08640.116;23595 B08640.72;23810 B08640.101;23886 B08640.73;27555 B08640.117;27690 B08640.133;28599 B08640.103;28853 B08640.77;32379 B08640.118;32485 B08640.80;32910 B08640.105;33037 B08640.81;27555 B08640.119;27690 B08640.134;28599 B08640.107;28853 B08640.85;32379 B08640.120;32485 B08640.88;32910 B08640.109;33037 B08640.89;35053 B08640.121;35104 B08640.92;35352 B08640.111;35413 B08640.93;35505 B08640.122;35550 B08640.96;35588 B08640.113;35621 B08640.97"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07325 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-486477) 67108864, degreeTerms% "07325 1;07327 -1;19431 -1;19931 -1;20181 -1;20338 -1;23553 -1;23595 -1;23810 -1;23886 -1;27589 -2;27710 -2;28618 -2;28883 -2;32379 -2;32485 -2;32910 -2;33037 -2;35060 -1;35111 -1;35360 -1;35421 -1;35505 -1;35550 -1;35588 -1;35621 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07327 B08640.65;19431 B08640.128;19931 B08640.70;20181 B08640.100;20338 B08640.71;23553 B08640.116;23595 B08640.72;23810 B08640.101;23886 B08640.73;27589 B08640.125;27710 B08640.78;28618 B08640.104;28883 B08640.79;32379 B08640.118;32485 B08640.80;32910 B08640.105;33037 B08640.81;27589 B08640.129;27710 B08640.86;28618 B08640.108;28883 B08640.87;32379 B08640.120;32485 B08640.88;32910 B08640.109;33037 B08640.89;35060 B08640.127;35111 B08640.94;35360 B08640.112;35421 B08640.95;35505 B08640.122;35550 B08640.96;35588 B08640.113;35621 B08640.97"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07325 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-719929) 67108864, degreeTerms% "07325 1;07326 -1;24201 -1;24608 -1;25201 -1;25278 -1;27555 -1;27690 -1;28599 -1;28853 -1;27589 -1;27710 -1;28618 -1;28883 -1;32379 -1;32485 -1;32910 -1;33037 -1;32545 -1;34707 -1;34806 -1;34842 -1;35053 -1;35104 -1;35352 -1;35413 -1;35060 -1;35111 -1;35360 -1;35421 -1;35505 -1;35550 -1;35588 -1;35621 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07326 B08640.123;24201 B08640.124;24608 B08640.74;25201 B08640.102;25278 B08640.75;27555 B08640.117;27690 B08640.133;28599 B08640.103;28853 B08640.77;27589 B08640.125;27710 B08640.78;28618 B08640.104;28883 B08640.79;32379 B08640.118;32485 B08640.80;32910 B08640.105;33037 B08640.81;32545 B08640.126;34707 B08640.130;34806 B08640.110;34842 B08640.91;35053 B08640.121;35104 B08640.92;35352 B08640.111;35413 B08640.93;35060 B08640.127;35111 B08640.94;35360 B08640.112;35421 B08640.95;35505 B08640.122;35550 B08640.96;35588 B08640.113;35621 B08640.97"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-719929) 67108864, degreeTerms% "07325 1;07326 -1;24201 -1;24608 -1;25201 -1;25278 -1;27555 -1;27690 -1;28599 -1;28853 -1;27589 -1;27710 -1;28618 -1;28883 -1;32379 -1;32485 -1;32910 -1;33037 -1;32545 -1;34707 -1;34806 -1;34842 -1;35053 -1;35104 -1;35352 -1;35413 -1;35060 -1;35111 -1;35360 -1;35421 -1;35505 -1;35550 -1;35588 -1;35621 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07331 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-914769) 67108864, degreeTerms% "07331 1;07335 -1;16841 -1;17503 -1;19928 -2;20325 -2;23596 -1;23887 -1;24609 -2;25280 -2;27695 -4;28856 -4;32486 -2;33038 -2;34708 -1;34843 -1;35105 -2;35414 -2;35551 -1;35622 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07335 B08640.65;16841 B08640.66;17503 B08640.67;19928 B08640.132;20325 B08640.69;19928 B08640.135;20325 B08640.71;23596 B08640.72;23887 B08640.73;24609 B08640.74;25280 B08640.75;27695 B08640.133;28856 B08640.77;27695 B08640.136;28856 B08640.79;32486 B08640.80;33038 B08640.81;24609 B08640.82;25280 B08640.83;27695 B08640.134;28856 B08640.85;27695 B08640.137;28856 B08640.87;32486 B08640.88;33038 B08640.89;34708 B08640.130;34843 B08640.91;35105 B08640.92;35414 B08640.93;35105 B08640.94;35414 B08640.95;35551 B08640.96;35622 B08640.97"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07331 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1431591) 67108864, degreeTerms% "07331 1;07334 -1;17314 -1;17503 -1;20175 -2;20325 -2;23811 -1;23887 -1;25203 -2;25280 -2;28601 -4;28856 -4;32911 -2;33038 -2;34807 -1;34843 -1;35353 -2;35414 -2;35589 -1;35622 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07334 B08640.65;17314 B08640.98;17503 B08640.67;20175 B08640.99;20325 B08640.69;20175 B08640.100;20325 B08640.71;23811 B08640.101;23887 B08640.73;25203 B08640.102;25280 B08640.75;28601 B08640.103;28856 B08640.77;28601 B08640.104;28856 B08640.79;32911 B08640.105;33038 B08640.81;25203 B08640.106;25280 B08640.83;28601 B08640.107;28856 B08640.85;28601 B08640.108;28856 B08640.87;32911 B08640.109;33038 B08640.89;34807 B08640.110;34843 B08640.91;35353 B08640.111;35414 B08640.93;35353 B08640.112;35414 B08640.95;35589 B08640.113;35622 B08640.97"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07331 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-623851) 33554432, degreeTerms% "07331 1;07333 -1;19409 -1;19928 -1;20175 -1;20325 -1;23554 -1;23596 -1;23811 -1;23887 -1;27559 -2;27695 -2;28601 -2;28856 -2;32380 -2;32486 -2;32911 -2;33038 -2;35054 -1;35105 -1;35353 -1;35414 -1;35506 -1;35551 -1;35589 -1;35622 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07333 B08640.114;19409 B08640.115;19928 B08640.132;20175 B08640.99;20325 B08640.69;23554 B08640.116;23596 B08640.72;23811 B08640.101;23887 B08640.73;27559 B08640.117;27695 B08640.133;28601 B08640.103;28856 B08640.77;32380 B08640.118;32486 B08640.80;32911 B08640.105;33038 B08640.81;27559 B08640.119;27695 B08640.134;28601 B08640.107;28856 B08640.85;32380 B08640.120;32486 B08640.88;32911 B08640.109;33038 B08640.89;35054 B08640.121;35105 B08640.92;35353 B08640.111;35414 B08640.93;35506 B08640.122;35551 B08640.96;35589 B08640.113;35622 B08640.97"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-623851) 33554432, degreeTerms% "07331 1;07333 -1;19409 -1;19928 -1;20175 -1;20325 -1;23554 -1;23596 -1;23811 -1;23887 -1;27559 -2;27695 -2;28601 -2;28856 -2;32380 -2;32486 -2;32911 -2;33038 -2;35054 -1;35105 -1;35353 -1;35414 -1;35506 -1;35551 -1;35589 -1;35622 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07331 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-51127) 8388608, degreeTerms% "07331 1;07332 -1;24202 -1;24609 -1;25203 -1;25280 -1;27559 -2;27695 -2;28601 -2;28856 -2;32380 -1;32486 -1;32911 -1;33038 -1;32546 -1;34708 -1;34807 -1;34843 -1;35054 -2;35105 -2;35353 -2;35414 -2;35506 -1;35551 -1;35589 -1;35622 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07332 B08640.123;24202 B08640.124;24609 B08640.74;25203 B08640.102;25280 B08640.75;27559 B08640.117;27695 B08640.133;28601 B08640.103;28856 B08640.77;27559 B08640.125;27695 B08640.136;28601 B08640.104;28856 B08640.79;32380 B08640.118;32486 B08640.80;32911 B08640.105;33038 B08640.81;32546 B08640.126;34708 B08640.130;34807 B08640.110;34843 B08640.91;35054 B08640.121;35105 B08640.92;35353 B08640.111;35414 B08640.93;35054 B08640.127;35105 B08640.94;35353 B08640.112;35414 B08640.95;35506 B08640.122;35551 B08640.96;35589 B08640.113;35622 B08640.97"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-51127) 8388608, degreeTerms% "07331 1;07332 -1;24202 -1;24609 -1;25203 -1;25280 -1;27559 -2;27695 -2;28601 -2;28856 -2;32380 -1;32486 -1;32911 -1;33038 -1;32546 -1;34708 -1;34807 -1;34843 -1;35054 -2;35105 -2;35353 -2;35414 -2;35506 -1;35551 -1;35589 -1;35622 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07336 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-37645) 4194304, degreeTerms% "07336 1;07342 -1;16842 -1;17504 -1;19927 -1;20326 -1;19933 -1;20339 -1;23597 -1;23888 -1;24601 -1;25279 -1;27692 -1;28855 -1;27704 -1;28875 -1;32487 -1;33039 -1;24610 -1;25281 -1;27694 -1;28857 -1;27711 -1;28884 -1;32488 -1;33040 -1;34702 -1;34844 -1;35106 -1;35415 -1;35112 -1;35422 -1;35552 -1;35623 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07342 B08640.65;16842 B08640.66;17504 B08640.67;19927 B08640.132;20326 B08640.69;19933 B08640.70;20339 B08640.71;23597 B08640.72;23888 B08640.73;24601 B08640.138;25279 B08640.75;27692 B08640.133;28855 B08640.77;27704 B08640.136;28875 B08640.79;32487 B08640.80;33039 B08640.81;24610 B08640.139;25281 B08640.83;27694 B08640.134;28857 B08640.85;27711 B08640.86;28884 B08640.87;32488 B08640.88;33040 B08640.89;34702 B08640.130;34844 B08640.91;35106 B08640.92;35415 B08640.93;35112 B08640.94;35422 B08640.95;35552 B08640.96;35623 B08640.97"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07336 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-230127) 16777216, degreeTerms% "07336 1;07341 -1;17315 -1;17504 -1;20176 -1;20326 -1;20182 -1;20339 -1;23812 -1;23888 -1;25202 -1;25279 -1;28600 -1;28855 -1;28610 -1;28875 -1;32912 -1;33039 -1;25204 -1;25281 -1;28602 -1;28857 -1;28619 -1;28884 -1;32913 -1;33040 -1;34808 -1;34844 -1;35354 -1;35415 -1;35361 -1;35422 -1;35590 -1;35623 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07341 B08640.65;17315 B08640.98;17504 B08640.67;20176 B08640.99;20326 B08640.69;20182 B08640.100;20339 B08640.71;23812 B08640.101;23888 B08640.73;25202 B08640.102;25279 B08640.75;28600 B08640.103;28855 B08640.77;28610 B08640.104;28875 B08640.79;32912 B08640.105;33039 B08640.81;25204 B08640.106;25281 B08640.83;28602 B08640.107;28857 B08640.85;28619 B08640.108;28884 B08640.87;32913 B08640.109;33040 B08640.89;34808 B08640.110;34844 B08640.91;35354 B08640.111;35415 B08640.93;35361 B08640.112;35422 B08640.95;35590 B08640.113;35623 B08640.97"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07336 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-442423) 33554432, degreeTerms% "07336 1;07340 -1;19408 -1;19927 -1;20176 -1;20326 -1;23555 -1;23597 -1;23812 -1;23888 -1;27557 -1;27692 -1;28600 -1;28855 -1;32381 -1;32487 -1;32912 -1;33039 -1;27558 -1;27694 -1;28602 -1;28857 -1;32382 -1;32488 -1;32913 -1;33040 -1;35055 -1;35106 -1;35354 -1;35415 -1;35507 -1;35552 -1;35590 -1;35623 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07340 B08640.65;19408 B08640.115;19927 B08640.132;20176 B08640.99;20326 B08640.69;23555 B08640.116;23597 B08640.72;23812 B08640.101;23888 B08640.73;27557 B08640.117;27692 B08640.133;28600 B08640.103;28855 B08640.77;32381 B08640.118;32487 B08640.80;32912 B08640.105;33039 B08640.81;27558 B08640.119;27694 B08640.134;28602 B08640.107;28857 B08640.85;32382 B08640.120;32488 B08640.88;32913 B08640.109;33040 B08640.89;35055 B08640.121;35106 B08640.92;35354 B08640.111;35415 B08640.93;35507 B08640.122;35552 B08640.96;35590 B08640.113;35623 B08640.97"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07336 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-454721) 33554432, degreeTerms% "07336 1;07339 -1;19428 -1;19933 -1;20182 -1;20339 -1;23555 -1;23597 -1;23812 -1;23888 -1;27576 -1;27704 -1;28610 -1;28875 -1;32381 -1;32487 -1;32912 -1;33039 -1;27583 -1;27711 -1;28619 -1;28884 -1;32382 -1;32488 -1;32913 -1;33040 -1;35061 -1;35112 -1;35361 -1;35422 -1;35507 -1;35552 -1;35590 -1;35623 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07339 B08640.65;19428 B08640.128;19933 B08640.70;20182 B08640.100;20339 B08640.71;23555 B08640.116;23597 B08640.72;23812 B08640.101;23888 B08640.73;27576 B08640.125;27704 B08640.136;28610 B08640.104;28875 B08640.79;32381 B08640.118;32487 B08640.80;32912 B08640.105;33039 B08640.81;27583 B08640.129;27711 B08640.86;28619 B08640.108;28884 B08640.87;32382 B08640.120;32488 B08640.88;32913 B08640.109;33040 B08640.89;35061 B08640.127;35112 B08640.94;35361 B08640.112;35422 B08640.95;35507 B08640.122;35552 B08640.96;35590 B08640.113;35623 B08640.97"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07336 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-808511) 67108864, degreeTerms% "07336 1;07338 -1;24179 -1;24601 -1;25202 -1;25279 -1;27557 -1;27692 -1;28600 -1;28855 -1;27576 -1;27704 -1;28610 -1;28875 -1;32381 -1;32487 -1;32912 -1;33039 -1;32530 -1;34702 -1;34808 -1;34844 -1;35055 -1;35106 -1;35354 -1;35415 -1;35061 -1;35112 -1;35361 -1;35422 -1;35507 -1;35552 -1;35590 -1;35623 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07338 B08640.65;24179 B08640.124;24601 B08640.138;25202 B08640.102;25279 B08640.75;27557 B08640.117;27692 B08640.133;28600 B08640.103;28855 B08640.77;27576 B08640.125;27704 B08640.136;28610 B08640.104;28875 B08640.79;32381 B08640.118;32487 B08640.80;32912 B08640.105;33039 B08640.81;32530 B08640.126;34702 B08640.130;34808 B08640.110;34844 B08640.91;35055 B08640.121;35106 B08640.92;35354 B08640.111;35415 B08640.93;35061 B08640.127;35112 B08640.94;35361 B08640.112;35422 B08640.95;35507 B08640.122;35552 B08640.96;35590 B08640.113;35623 B08640.97"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07336 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1130957) 67108864, degreeTerms% "07336 1;07337 -1;24203 -1;24610 -1;25204 -1;25281 -1;27558 -1;27694 -1;28602 -1;28857 -1;27583 -1;27711 -1;28619 -1;28884 -1;32382 -1;32488 -1;32913 -1;33040 -1;32530 -1;34702 -1;34808 -1;34844 -1;35055 -1;35106 -1;35354 -1;35415 -1;35061 -1;35112 -1;35361 -1;35422 -1;35507 -1;35552 -1;35590 -1;35623 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07337 B08640.65;24203 B08640.131;24610 B08640.139;25204 B08640.106;25281 B08640.83;27558 B08640.119;27694 B08640.134;28602 B08640.107;28857 B08640.85;27583 B08640.129;27711 B08640.86;28619 B08640.108;28884 B08640.87;32382 B08640.120;32488 B08640.88;32913 B08640.109;33040 B08640.89;32530 B08640.126;34702 B08640.130;34808 B08640.110;34844 B08640.91;35055 B08640.121;35106 B08640.92;35354 B08640.111;35415 B08640.93;35061 B08640.127;35112 B08640.94;35361 B08640.112;35422 B08640.95;35507 B08640.122;35552 B08640.96;35590 B08640.113;35623 B08640.97"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08688
end
