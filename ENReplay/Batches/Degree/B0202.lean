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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskMoves.Rows12864
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919
public import ENReplay.Keys.P020
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P044
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P056
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012
public import ENReplay.Keys.P055
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows12928

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10905 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-563479) 67108864, degreeTerms% "10905 1;10906 -1;28245 -1;28908 -1;32835 -1;33072 -1;29445 -1;30224 -1;34011 -1;34374 -1;37180 -1;37480 -1;39411 -1;39776 -1;37661 -1;37805 -1;40175 -1;40326 -1;40949 -1;41116 -1;41342 -2;41454 -2;42027 -1;42057 -1;42270 -1;42330 -1;42657 -2;42777 -2;42821 -1;42868 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10906 B12864.78;28245 B12864.57;28908 B12864.58;29445 B12864.9;30224 B12864.10;32835 B12864.37;33072 B12864.38;34011 B12864.11;34374 B12864.12;37180 B12864.51;37480 B12864.52;37661 B12864.13;37805 B12864.14;39411 B12864.39;39776 B12864.40;40175 B12864.15;40326 B12864.16;40949 B12864.59;41116 B12864.60;41342 B12864.25;41454 B12864.64;41342 B12864.45;41454 B12864.82;42027 B12864.27;42057 B12864.65;42270 B12864.55;42330 B12864.56;42657 B12864.29;42777 B12864.30;42657 B12864.47;42777 B12864.48;42821 B12864.31;42868 B12864.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10910 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1694135) 67108864, degreeTerms% "10910 1;10916 -1;18826 -1;20648 -1;20651 -1;21383 -1;27391 -1;29643 -1;29651 -1;32026 -1;28906 -1;30223 -1;33071 -1;34373 -1;37482 -1;37806 -1;39777 -1;40327 -1;28912 -1;33076 -1;30228 -1;34379 -1;37485 -1;39782 -1;37808 -1;40330 -1;41112 -1;41453 -1;41452 -1;42056 -1;42331 -1;42778 -1;42780 -1;42869 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10916 B12864.0;18826 B12864.63;20648 B12864.2;20651 B12864.34;21383 B12864.4;27391 B12864.50;29643 B12864.6;29651 B12864.36;32026 B12864.8;28906 B12864.58;30223 B12864.10;33071 B12864.38;34373 B12864.12;37482 B12864.52;37806 B12864.14;39777 B12864.40;40327 B12864.16;28912 B12864.62;33076 B12864.18;30228 B12864.42;34379 B12864.20;37485 B12864.54;39782 B12864.22;37808 B12864.44;40330 B12864.24;41112 B12864.83;41453 B12864.64;41452 B12864.46;42056 B12864.84;42331 B12864.56;42778 B12864.30;42780 B12864.48;42869 B12864.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10910 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-343459) 16777216, degreeTerms% "10910 1;10915 -1;19689 -1;20648 -1;21268 -1;21383 -1;29056 -1;29643 -1;31887 -1;32026 -1;29443 -1;30223 -1;34009 -1;34373 -1;37663 -1;37806 -1;40176 -1;40327 -1;32840 -1;33076 -1;34017 -1;34379 -1;39417 -1;39782 -1;40181 -1;40330 -1;41341 -1;41453 -1;42023 -1;42056 -1;42658 -1;42778 -1;42822 -1;42869 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10915 B12864.0;19689 B12864.1;20648 B12864.2;21268 B12864.3;21383 B12864.4;29056 B12864.5;29643 B12864.6;31887 B12864.7;32026 B12864.8;29443 B12864.9;30223 B12864.10;34009 B12864.11;34373 B12864.12;37663 B12864.13;37806 B12864.14;40176 B12864.15;40327 B12864.16;32840 B12864.17;33076 B12864.18;34017 B12864.19;34379 B12864.20;39417 B12864.21;39782 B12864.22;40181 B12864.23;40330 B12864.24;41341 B12864.25;41453 B12864.64;42023 B12864.85;42056 B12864.84;42658 B12864.29;42778 B12864.30;42822 B12864.31;42869 B12864.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10910 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1358267) 67108864, degreeTerms% "10910 1;10914 -1;19696 -1;20651 -1;21268 -1;21383 -1;29075 -1;29651 -1;31887 -1;32026 -1;32833 -1;33071 -1;34009 -1;34373 -1;39412 -1;39777 -1;40176 -1;40327 -1;29462 -1;30228 -1;34017 -1;34379 -1;37685 -1;37808 -1;40181 -1;40330 -1;41337 -1;41452 -1;42023 -1;42056 -1;42660 -1;42780 -1;42822 -1;42869 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10914 B12864.0;19696 B12864.33;20651 B12864.34;21268 B12864.3;21383 B12864.4;29075 B12864.35;29651 B12864.36;31887 B12864.7;32026 B12864.8;32833 B12864.37;33071 B12864.38;34009 B12864.11;34373 B12864.12;39412 B12864.39;39777 B12864.40;40176 B12864.15;40327 B12864.16;29462 B12864.41;30228 B12864.42;34017 B12864.19;34379 B12864.20;37685 B12864.43;37808 B12864.44;40181 B12864.23;40330 B12864.24;41337 B12864.45;41452 B12864.46;42023 B12864.85;42056 B12864.84;42660 B12864.47;42780 B12864.48;42822 B12864.31;42869 B12864.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10910 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-73633) 4194304, degreeTerms% "10910 1;10913 -1;26475 -1;27391 -1;29056 -1;29643 -1;29075 -1;29651 -1;31887 -1;32026 -1;37182 -1;37482 -1;37663 -1;37806 -1;39412 -1;39777 -1;40176 -1;40327 -1;37191 -1;37485 -1;39417 -1;39782 -1;37685 -1;37808 -1;40181 -1;40330 -1;42271 -1;42331 -1;42658 -1;42778 -1;42660 -1;42780 -1;42822 -1;42869 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10913 B12864.0;26475 B12864.49;27391 B12864.50;29056 B12864.5;29643 B12864.6;29075 B12864.35;29651 B12864.36;31887 B12864.7;32026 B12864.8;37182 B12864.51;37482 B12864.52;37663 B12864.13;37806 B12864.14;39412 B12864.39;39777 B12864.40;40176 B12864.15;40327 B12864.16;37191 B12864.53;37485 B12864.54;39417 B12864.21;39782 B12864.22;37685 B12864.43;37808 B12864.44;40181 B12864.23;40330 B12864.24;42271 B12864.55;42331 B12864.56;42658 B12864.29;42778 B12864.30;42660 B12864.47;42780 B12864.48;42822 B12864.31;42869 B12864.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10910 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1055543) 67108864, degreeTerms% "10910 1;10912 -1;28243 -1;28906 -1;29443 -1;30223 -1;32833 -1;33071 -1;34009 -1;34373 -1;37182 -1;37482 -1;37663 -1;37806 -1;39412 -1;39777 -1;40176 -1;40327 -1;40945 -1;41112 -1;41341 -1;41453 -1;41337 -1;41452 -1;42023 -1;42056 -1;42271 -1;42331 -1;42658 -1;42778 -1;42660 -1;42780 -1;42822 -1;42869 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10912 B12864.0;28243 B12864.57;28906 B12864.58;29443 B12864.9;30223 B12864.10;32833 B12864.37;33071 B12864.38;34009 B12864.11;34373 B12864.12;37182 B12864.51;37482 B12864.52;37663 B12864.13;37806 B12864.14;39412 B12864.39;39777 B12864.40;40176 B12864.15;40327 B12864.16;40945 B12864.86;41112 B12864.83;41341 B12864.25;41453 B12864.64;41337 B12864.45;41452 B12864.46;42023 B12864.85;42056 B12864.84;42271 B12864.55;42331 B12864.56;42658 B12864.29;42778 B12864.30;42660 B12864.47;42780 B12864.48;42822 B12864.31;42869 B12864.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10910 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-219463) 16777216, degreeTerms% "10910 1;10911 -1;28249 -1;28912 -1;32840 -1;33076 -1;29462 -1;30228 -1;34017 -1;34379 -1;37191 -1;37485 -1;39417 -1;39782 -1;37685 -1;37808 -1;40181 -1;40330 -1;40945 -1;41112 -1;41341 -1;41453 -1;41337 -1;41452 -1;42023 -1;42056 -1;42271 -1;42331 -1;42658 -1;42778 -1;42660 -1;42780 -1;42822 -1;42869 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10911 B12864.0;28249 B12864.61;28912 B12864.62;32840 B12864.17;33076 B12864.18;29462 B12864.41;30228 B12864.42;34017 B12864.19;34379 B12864.20;37191 B12864.53;37485 B12864.54;39417 B12864.21;39782 B12864.22;37685 B12864.43;37808 B12864.44;40181 B12864.23;40330 B12864.24;40945 B12864.86;41112 B12864.83;41341 B12864.25;41453 B12864.64;41337 B12864.45;41452 B12864.46;42023 B12864.85;42056 B12864.84;42271 B12864.55;42331 B12864.56;42658 B12864.29;42778 B12864.30;42660 B12864.47;42780 B12864.48;42822 B12864.31;42869 B12864.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10917 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-976583) 67108864, degreeTerms% "10917 1;10923 -1;18827 -1;20649 -1;20655 -1;21384 -1;27392 -1;29650 -1;29657 -1;32028 -1;28909 -1;30226 -1;33074 -1;34376 -1;37484 -1;37807 -1;39780 -1;40328 -1;28913 -1;33078 -1;30230 -1;34385 -1;37491 -1;39795 -1;37814 -1;40339 -1;41109 -1;41449 -1;41455 -1;42053 -1;42332 -1;42779 -1;42784 -1;42870 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10923 B12864.0;18827 B12864.63;20649 B12864.2;20655 B12864.34;21384 B12864.4;27392 B12864.79;29650 B12864.6;29657 B12864.36;32028 B12864.8;28909 B12864.58;30226 B12864.10;33074 B12864.38;34376 B12864.12;37484 B12864.80;37807 B12864.14;39780 B12864.40;40328 B12864.16;28913 B12864.62;33078 B12864.18;30230 B12864.42;34385 B12864.20;37491 B12864.54;39795 B12864.22;37814 B12864.44;40339 B12864.24;41109 B12864.60;41449 B12864.26;41455 B12864.46;42053 B12864.28;42332 B12864.56;42779 B12864.30;42784 B12864.48;42870 B12864.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10917 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-800711) 67108864, degreeTerms% "10917 1;10922 -1;19690 -1;20649 -1;21270 -1;21384 -1;29073 -1;29650 -1;31894 -1;32028 -1;29455 -1;30226 -1;34013 -1;34376 -1;37683 -1;37807 -1;40179 -1;40328 -1;32842 -1;33078 -1;34019 -1;34385 -1;39430 -1;39795 -1;40194 -1;40339 -1;41334 -1;41449 -1;42020 -1;42053 -1;42659 -1;42779 -1;42823 -1;42870 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10922 B12864.0;19690 B12864.1;20649 B12864.2;21270 B12864.3;21384 B12864.4;29073 B12864.5;29650 B12864.6;31894 B12864.7;32028 B12864.8;29455 B12864.9;30226 B12864.10;34013 B12864.11;34376 B12864.12;37683 B12864.13;37807 B12864.14;40179 B12864.15;40328 B12864.16;32842 B12864.17;33078 B12864.18;34019 B12864.19;34385 B12864.20;39430 B12864.21;39795 B12864.22;40194 B12864.23;40339 B12864.24;41334 B12864.25;41449 B12864.26;42020 B12864.27;42053 B12864.28;42659 B12864.29;42779 B12864.30;42823 B12864.31;42870 B12864.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10917 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-110111) 8388608, degreeTerms% "10917 1;10921 -1;19725 -1;20655 -1;21270 -1;21384 -1;29080 -1;29657 -1;31894 -1;32028 -1;32837 -1;33074 -1;34013 -1;34376 -1;39415 -1;39780 -1;40179 -1;40328 -1;29485 -1;30230 -1;34019 -1;34385 -1;37692 -1;37814 -1;40194 -1;40339 -1;41345 -1;41455 -1;42020 -1;42053 -1;42664 -1;42784 -1;42823 -1;42870 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10921 B12864.0;19725 B12864.33;20655 B12864.34;21270 B12864.3;21384 B12864.4;29080 B12864.69;29657 B12864.36;31894 B12864.7;32028 B12864.8;32837 B12864.37;33074 B12864.38;34013 B12864.11;34376 B12864.12;39415 B12864.39;39780 B12864.40;40179 B12864.15;40328 B12864.16;29485 B12864.41;30230 B12864.42;34019 B12864.19;34385 B12864.20;37692 B12864.70;37814 B12864.44;40194 B12864.23;40339 B12864.24;41345 B12864.45;41455 B12864.46;42020 B12864.27;42053 B12864.28;42664 B12864.47;42784 B12864.48;42823 B12864.31;42870 B12864.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10917 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-309829) 33554432, degreeTerms% "10917 1;10920 -1;26495 -1;27392 -1;29073 -1;29650 -1;29080 -1;29657 -1;31894 -1;32028 -1;37190 -1;37484 -1;37683 -1;37807 -1;39415 -1;39780 -1;40179 -1;40328 -1;37202 -1;37491 -1;39430 -1;39795 -1;37692 -1;37814 -1;40194 -1;40339 -1;42272 -1;42332 -1;42659 -1;42779 -1;42664 -1;42784 -1;42823 -1;42870 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10920 B12864.0;26495 B12864.49;27392 B12864.79;29073 B12864.5;29650 B12864.6;29080 B12864.69;29657 B12864.36;31894 B12864.7;32028 B12864.8;37190 B12864.51;37484 B12864.80;37683 B12864.13;37807 B12864.14;39415 B12864.39;39780 B12864.40;40179 B12864.15;40328 B12864.16;37202 B12864.53;37491 B12864.54;39430 B12864.21;39795 B12864.22;37692 B12864.70;37814 B12864.44;40194 B12864.23;40339 B12864.24;42272 B12864.55;42332 B12864.56;42659 B12864.29;42779 B12864.30;42664 B12864.47;42784 B12864.48;42823 B12864.31;42870 B12864.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10917 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-332311) 33554432, degreeTerms% "10917 1;10919 -1;28246 -1;28909 -1;29455 -1;30226 -1;32837 -1;33074 -1;34013 -1;34376 -1;37190 -1;37484 -1;37683 -1;37807 -1;39415 -1;39780 -1;40179 -1;40328 -1;40942 -1;41109 -1;41334 -1;41449 -1;41345 -1;41455 -1;42020 -1;42053 -1;42272 -1;42332 -1;42659 -1;42779 -1;42664 -1;42784 -1;42823 -1;42870 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10919 B12864.0;28246 B12864.57;28909 B12864.58;29455 B12864.9;30226 B12864.10;32837 B12864.37;33074 B12864.38;34013 B12864.11;34376 B12864.12;37190 B12864.51;37484 B12864.80;37683 B12864.13;37807 B12864.14;39415 B12864.39;39780 B12864.40;40179 B12864.15;40328 B12864.16;40942 B12864.59;41109 B12864.60;41334 B12864.25;41449 B12864.26;41345 B12864.45;41455 B12864.46;42020 B12864.27;42053 B12864.28;42272 B12864.55;42332 B12864.56;42659 B12864.29;42779 B12864.30;42664 B12864.47;42784 B12864.48;42823 B12864.31;42870 B12864.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10917 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-121395) 16777216, degreeTerms% "10917 1;10918 -1;28250 -1;28913 -1;32842 -1;33078 -1;29485 -1;30230 -1;34019 -1;34385 -1;37202 -1;37491 -1;39430 -1;39795 -1;37692 -1;37814 -1;40194 -1;40339 -1;40942 -1;41109 -1;41334 -1;41449 -1;41345 -1;41455 -1;42020 -1;42053 -1;42272 -1;42332 -1;42659 -1;42779 -1;42664 -1;42784 -1;42823 -1;42870 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10918 B12864.0;28250 B12864.61;28913 B12864.62;32842 B12864.17;33078 B12864.18;29485 B12864.41;30230 B12864.42;34019 B12864.19;34385 B12864.20;37202 B12864.53;37491 B12864.54;39430 B12864.21;39795 B12864.22;37692 B12864.70;37814 B12864.44;40194 B12864.23;40339 B12864.24;40942 B12864.59;41109 B12864.60;41334 B12864.25;41449 B12864.26;41345 B12864.45;41455 B12864.46;42020 B12864.27;42053 B12864.28;42272 B12864.55;42332 B12864.56;42659 B12864.29;42779 B12864.30;42664 B12864.47;42784 B12864.48;42823 B12864.31;42870 B12864.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10924 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-699195) 67108864, degreeTerms% "10924 1;10928 -1;18828 -1;20652 -2;21385 -1;27393 -1;29652 -2;32029 -1;28910 -2;30227 -2;33075 -2;34378 -2;37486 -2;37809 -2;39783 -2;40331 -2;41111 -1;41451 -2;42055 -1;42333 -1;42781 -2;42871 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10928 B12864.78;18828 B12864.63;20652 B12864.2;20652 B12864.34;21385 B12864.4;27393 B12864.79;29652 B12864.6;29652 B12864.36;32029 B12864.8;28910 B12864.58;30227 B12864.10;33075 B12864.38;34378 B12864.12;37486 B12864.80;37809 B12864.14;39783 B12864.40;40331 B12864.16;28910 B12864.62;33075 B12864.18;30227 B12864.42;34378 B12864.20;37486 B12864.54;39783 B12864.22;37809 B12864.44;40331 B12864.24;41111 B12864.60;41451 B12864.26;41451 B12864.46;42055 B12864.28;42333 B12864.56;42781 B12864.30;42781 B12864.48;42871 B12864.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10924 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-334339) 33554432, degreeTerms% "10924 1;10927 -1;19697 -1;20652 -1;21272 -1;21385 -1;29077 -1;29652 -1;31895 -1;32029 -1;29460 -1;30227 -1;34015 -2;34378 -2;37687 -1;37809 -1;40182 -2;40331 -2;32838 -1;33075 -1;39418 -1;39783 -1;41336 -1;41451 -1;42022 -1;42055 -1;42661 -1;42781 -1;42824 -1;42871 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10927 B12864.78;19697 B12864.1;20652 B12864.2;21272 B12864.81;21385 B12864.4;29077 B12864.5;29652 B12864.6;31895 B12864.7;32029 B12864.8;29460 B12864.9;30227 B12864.10;34015 B12864.11;34378 B12864.12;37687 B12864.13;37809 B12864.14;40182 B12864.15;40331 B12864.16;32838 B12864.17;33075 B12864.18;34015 B12864.19;34378 B12864.20;39418 B12864.21;39783 B12864.22;40182 B12864.23;40331 B12864.24;41336 B12864.25;41451 B12864.26;42022 B12864.27;42055 B12864.28;42661 B12864.29;42781 B12864.30;42824 B12864.31;42871 B12864.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10924 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-334339) 33554432, degreeTerms% "10924 1;10927 -1;19697 -1;20652 -1;21272 -1;21385 -1;29077 -1;29652 -1;31895 -1;32029 -1;32838 -1;33075 -1;34015 -2;34378 -2;39418 -1;39783 -1;40182 -2;40331 -2;29460 -1;30227 -1;37687 -1;37809 -1;41336 -1;41451 -1;42022 -1;42055 -1;42661 -1;42781 -1;42824 -1;42871 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10927 B12864.78;19697 B12864.1;20652 B12864.2;21272 B12864.81;21385 B12864.4;29077 B12864.5;29652 B12864.6;31895 B12864.7;32029 B12864.8;29460 B12864.9;30227 B12864.10;34015 B12864.11;34378 B12864.12;37687 B12864.13;37809 B12864.14;40182 B12864.15;40331 B12864.16;32838 B12864.17;33075 B12864.18;34015 B12864.19;34378 B12864.20;39418 B12864.21;39783 B12864.22;40182 B12864.23;40331 B12864.24;41336 B12864.25;41451 B12864.26;42022 B12864.27;42055 B12864.28;42661 B12864.29;42781 B12864.30;42824 B12864.31;42871 B12864.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12928
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12944

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10924 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-394051) 67108864, degreeTerms% "10924 1;10926 -1;26496 -1;27393 -1;29077 -2;29652 -2;31895 -1;32029 -1;37193 -2;37486 -2;37687 -2;37809 -2;39418 -2;39783 -2;40182 -2;40331 -2;42273 -1;42333 -1;42661 -2;42781 -2;42824 -1;42871 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10926 B12864.78;26496 B12864.49;27393 B12864.79;29077 B12864.5;29652 B12864.6;29077 B12864.35;29652 B12864.36;31895 B12864.7;32029 B12864.8;37193 B12864.51;37486 B12864.80;37687 B12864.13;37809 B12864.14;39418 B12864.39;39783 B12864.40;40182 B12864.15;40331 B12864.16;37193 B12864.53;37486 B12864.54;39418 B12864.21;39783 B12864.22;37687 B12864.43;37809 B12864.44;40182 B12864.23;40331 B12864.24;42273 B12864.55;42333 B12864.56;42661 B12864.29;42781 B12864.30;42661 B12864.47;42781 B12864.48;42824 B12864.31;42871 B12864.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10924 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-696147) 67108864, degreeTerms% "10924 1;10925 -1;28247 -1;28910 -1;29460 -1;30227 -1;32838 -1;33075 -1;34015 -1;34378 -1;37193 -1;37486 -1;37687 -1;37809 -1;39418 -1;39783 -1;40182 -1;40331 -1;40944 -1;41111 -1;41336 -2;41451 -2;42022 -1;42055 -1;42273 -1;42333 -1;42661 -2;42781 -2;42824 -1;42871 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10925 B12864.78;28247 B12864.57;28910 B12864.58;29460 B12864.9;30227 B12864.10;32838 B12864.37;33075 B12864.38;34015 B12864.11;34378 B12864.12;37193 B12864.51;37486 B12864.80;37687 B12864.13;37809 B12864.14;39418 B12864.39;39783 B12864.40;40182 B12864.15;40331 B12864.16;40944 B12864.59;41111 B12864.60;41336 B12864.25;41451 B12864.26;41336 B12864.45;41451 B12864.46;42022 B12864.27;42055 B12864.28;42273 B12864.55;42333 B12864.56;42661 B12864.29;42781 B12864.30;42661 B12864.47;42781 B12864.48;42824 B12864.31;42871 B12864.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10924 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-696147) 67108864, degreeTerms% "10924 1;10925 -1;28247 -1;28910 -1;32838 -1;33075 -1;29460 -1;30227 -1;34015 -1;34378 -1;37193 -1;37486 -1;39418 -1;39783 -1;37687 -1;37809 -1;40182 -1;40331 -1;40944 -1;41111 -1;41336 -2;41451 -2;42022 -1;42055 -1;42273 -1;42333 -1;42661 -2;42781 -2;42824 -1;42871 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10925 B12864.78;28247 B12864.57;28910 B12864.58;29460 B12864.9;30227 B12864.10;32838 B12864.37;33075 B12864.38;34015 B12864.11;34378 B12864.12;37193 B12864.51;37486 B12864.80;37687 B12864.13;37809 B12864.14;39418 B12864.39;39783 B12864.40;40182 B12864.15;40331 B12864.16;40944 B12864.59;41111 B12864.60;41336 B12864.25;41451 B12864.26;41336 B12864.45;41451 B12864.46;42022 B12864.27;42055 B12864.28;42273 B12864.55;42333 B12864.56;42661 B12864.29;42781 B12864.30;42661 B12864.47;42781 B12864.48;42824 B12864.31;42871 B12864.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10929 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1655787) 33554432, degreeTerms% "10929 1;10932 -1;19198 -1;20656 -1;21167 -1;21386 -1;27782 -1;29904 -2;33518 -2;34391 -2;27788 -1;29915 -1;33539 -1;34403 -1;37495 -1;40373 -2;40559 -2;33085 -1;35463 -1;36148 -1;36401 -1;42101 -1;42347 -2;33556 -1;40390 -1;42107 -1;42358 -1;42887 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10932 B12864.87;19198 B12864.88;20656 B12864.89;21167 B12864.90;21386 B12864.91;27782 B12864.92;29904 B12864.93;33518 B12864.94;34391 B12864.95;27788 B12864.96;29915 B12864.97;33539 B12864.98;34403 B12864.99;29904 B12864.100;37495 B12864.101;40373 B12864.102;40559 B12864.103;33085 B12864.104;35463 B12864.105;36148 B12864.106;36401 B12864.107;33518 B12864.108;40373 B12864.109;42101 B12864.110;42347 B12864.111;33556 B12864.112;40390 B12864.113;42107 B12864.114;42358 B12864.115;34391 B12864.116;40559 B12864.117;42347 B12864.118;42887 B12864.119"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10929 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (891433) 67108864, degreeTerms% "10929 1;10931 -1;19216 -1;20656 -1;21179 -1;21386 -1;27788 -1;29904 -1;33556 -1;34391 -1;27809 -1;29915 -2;33563 -2;34403 -2;37495 -1;40390 -2;40559 -2;33095 -1;35463 -1;36159 -1;36401 -1;33539 -1;40373 -1;42107 -1;42347 -1;42123 -1;42358 -2;42887 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10931 B12864.87;19216 B12864.120;20656 B12864.89;21179 B12864.121;21386 B12864.91;27788 B12864.122;29904 B12864.93;33556 B12864.123;34391 B12864.95;27809 B12864.124;29915 B12864.97;33563 B12864.125;34403 B12864.99;29915 B12864.126;37495 B12864.101;40390 B12864.127;40559 B12864.103;33095 B12864.128;35463 B12864.105;36159 B12864.129;36401 B12864.107;33539 B12864.130;40373 B12864.109;42107 B12864.131;42347 B12864.111;33563 B12864.132;40390 B12864.113;42123 B12864.133;42358 B12864.115;34403 B12864.134;40559 B12864.117;42358 B12864.135;42887 B12864.119"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10929 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (184180516918461969862186257589209559) 6072066657502822484839632301002326016, degreeTerms% "10929 1;10930 -1;20815 -1;21167 -1;21179 -1;21386 -1;33085 -1;33518 -1;33556 -1;34391 -1;33095 -1;33539 -1;33563 -1;34403 -1;35463 -1;40373 -1;40390 -1;40559 -1;35681 -1;36148 -2;36159 -2;36401 -2;42101 -1;42107 -2;42347 -2;42123 -1;42358 -2;42887 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10930 B12864.87;20815 B12864.136;21167 B12864.90;21179 B12864.121;21386 B12864.91;33085 B12864.137;33518 B12864.94;33556 B12864.123;34391 B12864.95;33095 B12864.138;33539 B12864.98;33563 B12864.125;34403 B12864.99;35463 B12864.139;40373 B12864.102;40390 B12864.127;40559 B12864.103;35681 B12864.140;36148 B12864.106;36159 B12864.129;36401 B12864.107;36148 B12864.141;42101 B12864.110;42107 B12864.131;42347 B12864.111;36159 B12864.142;42107 B12864.114;42123 B12864.133;42358 B12864.115;36401 B12864.143;42347 B12864.118;42358 B12864.135;42887 B12864.119"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10929 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1655787) 33554432, degreeTerms% "10929 1;10932 -1;19198 -1;27782 -1;27788 -1;29904 -2;33085 -1;33518 -2;33556 -1;34391 -2;20656 -1;29915 -1;37495 -1;35463 -1;40373 -2;40390 -1;40559 -2;21167 -1;33539 -1;36148 -1;42101 -1;42107 -1;42347 -2;21386 -1;34403 -1;36401 -1;42358 -1;42887 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10932 B12864.87;19198 B12864.88;20656 B12864.89;21167 B12864.90;21386 B12864.91;27782 B12864.92;29904 B12864.93;33518 B12864.94;34391 B12864.95;27788 B12864.96;29915 B12864.97;33539 B12864.98;34403 B12864.99;29904 B12864.100;37495 B12864.101;40373 B12864.102;40559 B12864.103;33085 B12864.104;35463 B12864.105;36148 B12864.106;36401 B12864.107;33518 B12864.108;40373 B12864.109;42101 B12864.110;42347 B12864.111;33556 B12864.112;40390 B12864.113;42107 B12864.114;42358 B12864.115;34391 B12864.116;40559 B12864.117;42347 B12864.118;42887 B12864.119"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10929 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (891433) 67108864, degreeTerms% "10929 1;10931 -1;19216 -1;27788 -1;27809 -1;29915 -2;33095 -1;33539 -1;33563 -2;34403 -2;20656 -1;29904 -1;37495 -1;35463 -1;40373 -1;40390 -2;40559 -2;21179 -1;33556 -1;36159 -1;42107 -1;42123 -1;42358 -2;21386 -1;34391 -1;36401 -1;42347 -1;42887 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10931 B12864.87;19216 B12864.120;20656 B12864.89;21179 B12864.121;21386 B12864.91;27788 B12864.122;29904 B12864.93;33556 B12864.123;34391 B12864.95;27809 B12864.124;29915 B12864.97;33563 B12864.125;34403 B12864.99;29915 B12864.126;37495 B12864.101;40390 B12864.127;40559 B12864.103;33095 B12864.128;35463 B12864.105;36159 B12864.129;36401 B12864.107;33539 B12864.130;40373 B12864.109;42107 B12864.131;42347 B12864.111;33563 B12864.132;40390 B12864.113;42123 B12864.133;42358 B12864.115;34403 B12864.134;40559 B12864.117;42358 B12864.135;42887 B12864.119"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10929 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (508893) 16777216, degreeTerms% "10929 1;10930 -1;20815 -1;33085 -1;33095 -1;35463 -1;35681 -1;36148 -2;36159 -2;36401 -2;21167 -1;33518 -1;33539 -1;40373 -1;42101 -1;42107 -2;42347 -2;21179 -1;33556 -1;33563 -1;40390 -1;42123 -1;42358 -2;21386 -1;34391 -1;34403 -1;40559 -1;42887 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10930 B12864.87;20815 B12864.136;21167 B12864.90;21179 B12864.121;21386 B12864.91;33085 B12864.137;33518 B12864.94;33556 B12864.123;34391 B12864.95;33095 B12864.138;33539 B12864.98;33563 B12864.125;34403 B12864.99;35463 B12864.139;40373 B12864.102;40390 B12864.127;40559 B12864.103;35681 B12864.140;36148 B12864.106;36159 B12864.129;36401 B12864.107;36148 B12864.141;42101 B12864.110;42107 B12864.131;42347 B12864.111;36159 B12864.142;42107 B12864.114;42123 B12864.133;42358 B12864.115;36401 B12864.143;42347 B12864.118;42358 B12864.135;42887 B12864.119"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10933 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (416695) 33554432, degreeTerms% "10933 1;10938 -1;19199 -1;20657 -1;21168 -1;21387 -1;27783 -2;29905 -2;33520 -2;34393 -2;29908 -1;37496 -1;40374 -1;40560 -1;33088 -1;35464 -1;36149 -1;36402 -1;33522 -2;40376 -2;42102 -2;42348 -2;34395 -1;40562 -1;42350 -1;42888 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10938 B12864.144;19199 B12864.88;20657 B12864.89;21168 B12864.90;21387 B12864.91;27783 B12864.92;29905 B12864.93;33520 B12864.94;34393 B12864.95;27783 B12864.96;29905 B12864.97;33520 B12864.98;34393 B12864.99;29908 B12864.100;37496 B12864.101;40374 B12864.102;40560 B12864.103;33088 B12864.104;35464 B12864.105;36149 B12864.106;36402 B12864.107;33522 B12864.108;40376 B12864.109;42102 B12864.110;42348 B12864.111;33522 B12864.112;40376 B12864.113;42102 B12864.114;42348 B12864.115;34395 B12864.116;40562 B12864.117;42350 B12864.118;42888 B12864.119"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10933 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (591543) 16777216, degreeTerms% "10933 1;10937 -1;19217 -1;20657 -1;21180 -1;21387 -1;27794 -2;29905 -2;33557 -2;34393 -2;29918 -1;37496 -1;40391 -1;40560 -1;33097 -1;35464 -1;36160 -1;36402 -1;33542 -2;40376 -2;42110 -2;42348 -2;34405 -1;40562 -1;42360 -1;42888 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10937 B12864.144;19217 B12864.120;20657 B12864.89;21180 B12864.121;21387 B12864.91;27794 B12864.122;29905 B12864.93;33557 B12864.123;34393 B12864.95;27794 B12864.145;29905 B12864.97;33557 B12864.125;34393 B12864.99;29918 B12864.126;37496 B12864.101;40391 B12864.127;40560 B12864.103;33097 B12864.128;35464 B12864.105;36160 B12864.129;36402 B12864.107;33542 B12864.130;40376 B12864.109;42110 B12864.131;42348 B12864.111;33542 B12864.132;40376 B12864.113;42110 B12864.146;42348 B12864.115;34405 B12864.134;40562 B12864.117;42360 B12864.135;42888 B12864.119"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10933 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-479596235152887216952767864835738199) 13856374333745918986868891555570122752, degreeTerms% "10933 1;10936 -1;20816 -1;21168 -1;21180 -1;21387 -1;33086 -2;33520 -2;33557 -2;34393 -2;35465 -1;40374 -1;40391 -1;40560 -1;35682 -1;36149 -1;36160 -1;36402 -1;36151 -2;42102 -2;42110 -2;42348 -2;36403 -1;42350 -1;42360 -1;42888 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10936 B12864.144;20816 B12864.136;21168 B12864.90;21180 B12864.121;21387 B12864.91;33086 B12864.137;33520 B12864.94;33557 B12864.123;34393 B12864.95;33086 B12864.138;33520 B12864.98;33557 B12864.125;34393 B12864.99;35465 B12864.139;40374 B12864.102;40391 B12864.127;40560 B12864.103;35682 B12864.140;36149 B12864.106;36160 B12864.129;36402 B12864.107;36151 B12864.141;42102 B12864.110;42110 B12864.131;42348 B12864.111;36151 B12864.142;42102 B12864.114;42110 B12864.146;42348 B12864.115;36403 B12864.143;42350 B12864.118;42360 B12864.135;42888 B12864.119"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10933 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3343739) 67108864, degreeTerms% "10933 1;10935 -1;19202 -1;27783 -1;27794 -1;29905 -1;33086 -1;33520 -1;33557 -1;34393 -1;20659 -1;29908 -1;29918 -1;37496 -1;35465 -1;40374 -1;40391 -1;40560 -1;21170 -1;33522 -1;33542 -1;40376 -1;36151 -1;42102 -1;42110 -1;42348 -1;21389 -1;34395 -1;34405 -1;40562 -1;36403 -1;42350 -1;42360 -1;42888 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10935 B12864.147;19202 B12864.148;27783 B12864.92;27794 B12864.122;29905 B12864.93;33086 B12864.137;33520 B12864.94;33557 B12864.123;34393 B12864.95;20659 B12864.149;29908 B12864.100;29918 B12864.126;37496 B12864.101;35465 B12864.139;40374 B12864.102;40391 B12864.127;40560 B12864.103;21170 B12864.150;33522 B12864.108;33542 B12864.130;40376 B12864.109;36151 B12864.141;42102 B12864.110;42110 B12864.131;42348 B12864.111;21389 B12864.151;34395 B12864.116;34405 B12864.134;40562 B12864.117;36403 B12864.143;42350 B12864.118;42360 B12864.135;42888 B12864.119"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-3343739) 67108864, degreeTerms% "10933 1;10935 -1;19202 -1;27783 -1;27794 -1;29905 -1;33086 -1;33520 -1;33557 -1;34393 -1;20659 -1;29908 -1;29918 -1;37496 -1;35465 -1;40374 -1;40391 -1;40560 -1;21170 -1;33522 -1;33542 -1;40376 -1;36151 -1;42102 -1;42110 -1;42348 -1;21389 -1;34395 -1;34405 -1;40562 -1;36403 -1;42350 -1;42360 -1;42888 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10933 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (3834643) 33554432, degreeTerms% "10933 1;10934 -1;20818 -1;33088 -1;33097 -1;35464 -1;35682 -1;36149 -1;36160 -1;36402 -1;21170 -2;33522 -2;33542 -2;40376 -2;36151 -2;42102 -2;42110 -2;42348 -2;21389 -1;34395 -1;34405 -1;40562 -1;36403 -1;42350 -1;42360 -1;42888 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10934 B12864.144;20818 B12864.152;33088 B12864.104;33097 B12864.128;35464 B12864.105;35682 B12864.140;36149 B12864.106;36160 B12864.129;36402 B12864.107;21170 B12864.150;33522 B12864.108;33542 B12864.130;40376 B12864.109;36151 B12864.141;42102 B12864.110;42110 B12864.131;42348 B12864.111;21170 B12864.153;33522 B12864.112;33542 B12864.132;40376 B12864.113;36151 B12864.142;42102 B12864.114;42110 B12864.146;42348 B12864.115;21389 B12864.151;34395 B12864.116;34405 B12864.134;40562 B12864.117;36403 B12864.143;42350 B12864.118;42360 B12864.135;42888 B12864.119"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10939 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2554497) 67108864, degreeTerms% "10939 1;10945 -1;19200 -1;20658 -1;21169 -1;21388 -1;27784 -1;29907 -1;33521 -1;34394 -1;27789 -1;29917 -1;33540 -1;34404 -1;29912 -1;37498 -1;40375 -1;40561 -1;33091 -1;35457 -1;36142 -1;36395 -1;33525 -1;40382 -1;42103 -1;42349 -1;33559 -1;40396 -1;42108 -1;42359 -1;34399 -1;40568 -1;42356 -1;42889 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10945 B12864.144;19200 B12864.88;20658 B12864.89;21169 B12864.154;21388 B12864.91;27784 B12864.92;29907 B12864.93;33521 B12864.94;34394 B12864.95;27789 B12864.96;29917 B12864.97;33540 B12864.98;34404 B12864.99;29912 B12864.100;37498 B12864.101;40375 B12864.102;40561 B12864.103;33091 B12864.104;35457 B12864.105;36142 B12864.155;36395 B12864.107;33525 B12864.108;40382 B12864.109;42103 B12864.110;42349 B12864.111;33559 B12864.112;40396 B12864.113;42108 B12864.114;42359 B12864.115;34399 B12864.116;40568 B12864.117;42356 B12864.118;42889 B12864.119"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows12944
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12960

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10939 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (4787743) 33554432, degreeTerms% "10939 1;10944 -1;19218 -1;20658 -1;21181 -1;21388 -1;27796 -1;29907 -1;33558 -1;34394 -1;27810 -1;29917 -1;33564 -1;34404 -1;29923 -1;37498 -1;40392 -1;40561 -1;33101 -1;35457 -1;36155 -1;36395 -1;33546 -1;40382 -1;42115 -1;42349 -1;33567 -1;40396 -1;42124 -1;42359 -1;34408 -1;40568 -1;42366 -1;42889 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10944 B12864.144;19218 B12864.120;20658 B12864.89;21181 B12864.121;21388 B12864.91;27796 B12864.122;29907 B12864.93;33558 B12864.123;34394 B12864.95;27810 B12864.124;29917 B12864.97;33564 B12864.125;34404 B12864.99;29923 B12864.126;37498 B12864.101;40392 B12864.127;40561 B12864.103;33101 B12864.128;35457 B12864.105;36155 B12864.129;36395 B12864.107;33546 B12864.130;40382 B12864.109;42115 B12864.131;42349 B12864.111;33567 B12864.132;40396 B12864.113;42124 B12864.133;42359 B12864.115;34408 B12864.134;40568 B12864.117;42366 B12864.135;42889 B12864.119"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10939 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (8555543) 67108864, degreeTerms% "10939 1;10943 -1;20817 -1;21169 -1;21181 -1;21388 -1;33087 -1;33521 -1;33558 -1;34394 -1;33096 -1;33540 -1;33564 -1;34404 -1;35467 -1;40375 -1;40392 -1;40561 -1;35679 -1;36142 -1;36155 -1;36395 -1;36151 -1;42103 -1;42115 -1;42349 -1;36161 -1;42108 -1;42124 -1;42359 -1;36406 -1;42356 -1;42366 -1;42889 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10943 B12864.144;20817 B12864.136;21169 B12864.154;21181 B12864.121;21388 B12864.91;33087 B12864.137;33521 B12864.94;33558 B12864.123;34394 B12864.95;33096 B12864.138;33540 B12864.98;33564 B12864.125;34404 B12864.99;35467 B12864.139;40375 B12864.102;40392 B12864.127;40561 B12864.103;35679 B12864.156;36142 B12864.155;36155 B12864.129;36395 B12864.107;36151 B12864.157;42103 B12864.110;42115 B12864.131;42349 B12864.111;36161 B12864.142;42108 B12864.114;42124 B12864.133;42359 B12864.115;36406 B12864.143;42356 B12864.118;42366 B12864.135;42889 B12864.119"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10939 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-522078633256605556669086143674531717) 6928187166872959493434445777785061376, degreeTerms% "10939 1;10942 -1;19205 -1;27784 -1;27796 -1;29907 -1;33087 -1;33521 -1;33558 -1;34394 -1;20662 -1;29912 -1;29923 -1;37498 -1;35467 -1;40375 -1;40392 -1;40561 -1;21170 -1;33525 -1;33546 -1;40382 -1;36151 -1;42103 -1;42115 -1;42349 -1;21392 -1;34399 -1;34408 -1;40568 -1;36406 -1;42356 -1;42366 -1;42889 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10942 B12864.144;19205 B12864.148;27784 B12864.92;27796 B12864.122;29907 B12864.93;33087 B12864.137;33521 B12864.94;33558 B12864.123;34394 B12864.95;20662 B12864.149;29912 B12864.100;29923 B12864.126;37498 B12864.101;35467 B12864.139;40375 B12864.102;40392 B12864.127;40561 B12864.103;21170 B12864.158;33525 B12864.108;33546 B12864.130;40382 B12864.109;36151 B12864.157;42103 B12864.110;42115 B12864.131;42349 B12864.111;21392 B12864.151;34399 B12864.116;34408 B12864.134;40568 B12864.117;36406 B12864.143;42356 B12864.118;42366 B12864.135;42889 B12864.119"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10939 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-6130643) 67108864, degreeTerms% "10939 1;10941 -1;19219 -1;27789 -1;27810 -1;29917 -1;33096 -1;33540 -1;33564 -1;34404 -1;20662 -1;29912 -1;29923 -1;37498 -1;35467 -1;40375 -1;40392 -1;40561 -1;21182 -1;33559 -1;33567 -1;40396 -1;36161 -1;42108 -1;42124 -1;42359 -1;21392 -1;34399 -1;34408 -1;40568 -1;36406 -1;42356 -1;42366 -1;42889 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10941 B12864.144;19219 B12864.159;27789 B12864.96;27810 B12864.124;29917 B12864.97;33096 B12864.138;33540 B12864.98;33564 B12864.125;34404 B12864.99;20662 B12864.149;29912 B12864.100;29923 B12864.126;37498 B12864.101;35467 B12864.139;40375 B12864.102;40392 B12864.127;40561 B12864.103;21182 B12864.153;33559 B12864.112;33567 B12864.132;40396 B12864.113;36161 B12864.142;42108 B12864.114;42124 B12864.133;42359 B12864.115;21392 B12864.151;34399 B12864.116;34408 B12864.134;40568 B12864.117;36406 B12864.143;42356 B12864.118;42366 B12864.135;42889 B12864.119"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10939 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (17956949) 67108864, degreeTerms% "10939 1;10940 -1;20809 -1;33091 -1;33101 -1;35457 -1;35679 -1;36142 -1;36155 -1;36395 -1;21170 -1;33525 -1;33546 -1;40382 -1;36151 -1;42103 -1;42115 -1;42349 -1;21182 -1;33559 -1;33567 -1;40396 -1;36161 -1;42108 -1;42124 -1;42359 -1;21392 -1;34399 -1;34408 -1;40568 -1;36406 -1;42356 -1;42366 -1;42889 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10940 B12864.144;20809 B12864.152;33091 B12864.104;33101 B12864.128;35457 B12864.105;35679 B12864.156;36142 B12864.155;36155 B12864.129;36395 B12864.107;21170 B12864.158;33525 B12864.108;33546 B12864.130;40382 B12864.109;36151 B12864.157;42103 B12864.110;42115 B12864.131;42349 B12864.111;21182 B12864.153;33559 B12864.112;33567 B12864.132;40396 B12864.113;36161 B12864.142;42108 B12864.114;42124 B12864.133;42359 B12864.115;21392 B12864.151;34399 B12864.116;34408 B12864.134;40568 B12864.117;36406 B12864.143;42356 B12864.118;42366 B12864.135;42889 B12864.119"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10946 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-682745) 33554432, degreeTerms% "10946 1;10948 -1;19203 -1;20660 -1;21171 -1;21390 -1;27786 -1;29909 -3;33523 -2;34397 -3;27791 -1;33541 -2;37499 -1;40377 -3;40563 -2;33089 -1;35466 -1;36152 -1;36404 -1;42104 -1;42351 -3;42109 -1;42890 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10948 B12864.160;19203 B12864.88;20660 B12864.89;21171 B12864.90;21390 B12864.91;27786 B12864.92;29909 B12864.93;33523 B12864.94;34397 B12864.95;27791 B12864.96;29909 B12864.161;33541 B12864.98;34397 B12864.162;29909 B12864.100;37499 B12864.101;40377 B12864.102;40563 B12864.103;33089 B12864.104;35466 B12864.105;36152 B12864.106;36404 B12864.107;33523 B12864.108;40377 B12864.109;42104 B12864.110;42351 B12864.111;33541 B12864.112;40377 B12864.163;42109 B12864.114;42351 B12864.164;34397 B12864.116;40563 B12864.117;42351 B12864.118;42890 B12864.119"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10946 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-682745) 33554432, degreeTerms% "10946 1;10948 -1;19203 -1;20660 -1;21171 -1;21390 -1;27791 -1;29909 -3;33541 -2;34397 -3;27786 -1;33523 -2;37499 -1;40377 -3;40563 -2;33089 -1;35466 -1;36152 -1;36404 -1;42109 -1;42351 -3;42104 -1;42890 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10948 B12864.160;19203 B12864.88;20660 B12864.89;21171 B12864.90;21390 B12864.91;27786 B12864.92;29909 B12864.93;33523 B12864.94;34397 B12864.95;27791 B12864.96;29909 B12864.161;33541 B12864.98;34397 B12864.162;29909 B12864.100;37499 B12864.101;40377 B12864.102;40563 B12864.103;33089 B12864.104;35466 B12864.105;36152 B12864.106;36404 B12864.107;33523 B12864.108;40377 B12864.109;42104 B12864.110;42351 B12864.111;33541 B12864.112;40377 B12864.163;42109 B12864.114;42351 B12864.164;34397 B12864.116;40563 B12864.117;42351 B12864.118;42890 B12864.119"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10946 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1653534672575780437501117991055) 35494216806390423241907689750528, degreeTerms% "10946 1;10947 -1;20819 -1;21171 -2;21390 -1;33089 -2;33523 -2;33541 -2;34397 -2;35466 -1;40377 -2;40563 -1;35683 -1;36152 -4;36404 -2;42104 -2;42109 -2;42351 -4;42890 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10947 B12864.87;20819 B12864.136;21171 B12864.90;21171 B12864.165;21390 B12864.91;33089 B12864.137;33523 B12864.94;33541 B12864.123;34397 B12864.95;33089 B12864.166;33541 B12864.98;33523 B12864.125;34397 B12864.162;35466 B12864.139;40377 B12864.102;40377 B12864.167;40563 B12864.103;35683 B12864.140;36152 B12864.106;36152 B12864.168;36404 B12864.107;36152 B12864.141;42104 B12864.110;42109 B12864.169;42351 B12864.111;36152 B12864.170;42109 B12864.114;42104 B12864.133;42351 B12864.164;36404 B12864.143;42351 B12864.118;42351 B12864.171;42890 B12864.119"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10946 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-682745) 33554432, degreeTerms% "10946 1;10948 -1;19203 -1;27786 -1;27791 -1;29909 -3;33089 -1;33523 -2;33541 -2;34397 -3;20660 -1;37499 -1;35466 -1;40377 -3;40563 -2;21171 -1;36152 -1;42104 -1;42109 -1;42351 -3;21390 -1;36404 -1;42890 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10948 B12864.160;19203 B12864.88;20660 B12864.89;21171 B12864.90;21390 B12864.91;27786 B12864.92;29909 B12864.93;33523 B12864.94;34397 B12864.95;27791 B12864.96;29909 B12864.161;33541 B12864.98;34397 B12864.162;29909 B12864.100;37499 B12864.101;40377 B12864.102;40563 B12864.103;33089 B12864.104;35466 B12864.105;36152 B12864.106;36404 B12864.107;33523 B12864.108;40377 B12864.109;42104 B12864.110;42351 B12864.111;33541 B12864.112;40377 B12864.163;42109 B12864.114;42351 B12864.164;34397 B12864.116;40563 B12864.117;42351 B12864.118;42890 B12864.119"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10946 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-682745) 33554432, degreeTerms% "10946 1;10948 -1;19203 -1;27791 -1;27786 -1;29909 -3;33089 -1;33541 -2;33523 -2;34397 -3;20660 -1;37499 -1;35466 -1;40377 -3;40563 -2;21171 -1;36152 -1;42109 -1;42104 -1;42351 -3;21390 -1;36404 -1;42890 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10948 B12864.160;19203 B12864.88;20660 B12864.89;21171 B12864.90;21390 B12864.91;27786 B12864.92;29909 B12864.93;33523 B12864.94;34397 B12864.95;27791 B12864.96;29909 B12864.161;33541 B12864.98;34397 B12864.162;29909 B12864.100;37499 B12864.101;40377 B12864.102;40563 B12864.103;33089 B12864.104;35466 B12864.105;36152 B12864.106;36404 B12864.107;33523 B12864.108;40377 B12864.109;42104 B12864.110;42351 B12864.111;33541 B12864.112;40377 B12864.163;42109 B12864.114;42351 B12864.164;34397 B12864.116;40563 B12864.117;42351 B12864.118;42890 B12864.119"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10946 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1563167) 33554432, degreeTerms% "10946 1;10947 -1;20819 -1;33089 -2;35466 -1;35683 -1;36152 -4;36404 -2;21171 -2;33523 -2;33541 -2;40377 -2;42104 -2;42109 -2;42351 -4;21390 -1;34397 -2;40563 -1;42890 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10947 B12864.87;20819 B12864.136;21171 B12864.90;21171 B12864.165;21390 B12864.91;33089 B12864.137;33523 B12864.94;33541 B12864.123;34397 B12864.95;33089 B12864.166;33541 B12864.98;33523 B12864.125;34397 B12864.162;35466 B12864.139;40377 B12864.102;40377 B12864.167;40563 B12864.103;35683 B12864.140;36152 B12864.106;36152 B12864.168;36404 B12864.107;36152 B12864.141;42104 B12864.110;42109 B12864.169;42351 B12864.111;36152 B12864.170;42109 B12864.114;42104 B12864.133;42351 B12864.164;36404 B12864.143;42351 B12864.118;42351 B12864.171;42890 B12864.119"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10949 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-7779317) 67108864, degreeTerms% "10949 1;10955 -1;19204 -1;20661 -1;21172 -1;21391 -1;27787 -1;29911 -1;33524 -1;34398 -1;27795 -1;29920 -1;33543 -1;34406 -1;29914 -1;37501 -1;40378 -1;40564 -1;33093 -1;35460 -1;36150 -1;36397 -1;33527 -1;40383 -1;42105 -1;42352 -1;33561 -1;40397 -1;42111 -1;42361 -1;34401 -1;40569 -1;42357 -1;42891 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10955 B12864.144;19204 B12864.88;20661 B12864.89;21172 B12864.90;21391 B12864.91;27787 B12864.92;29911 B12864.93;33524 B12864.94;34398 B12864.95;27795 B12864.96;29920 B12864.97;33543 B12864.98;34406 B12864.99;29914 B12864.100;37501 B12864.101;40378 B12864.102;40564 B12864.103;33093 B12864.104;35460 B12864.172;36150 B12864.106;36397 B12864.173;33527 B12864.108;40383 B12864.109;42105 B12864.110;42352 B12864.111;33561 B12864.112;40397 B12864.113;42111 B12864.114;42361 B12864.115;34401 B12864.116;40569 B12864.117;42357 B12864.118;42891 B12864.119"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10949 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (5473165) 33554432, degreeTerms% "10949 1;10954 -1;19209 -1;20661 -1;21177 -1;21391 -1;27792 -1;29911 -1;33549 -1;34398 -1;27801 -1;29920 -1;33550 -1;34406 -1;29921 -1;37501 -1;40385 -1;40564 -1;33099 -1;35460 -1;36146 -1;36397 -1;33544 -1;40383 -1;42114 -1;42352 -1;33565 -1;40397 -1;42117 -1;42361 -1;34407 -1;40569 -1;42365 -1;42891 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10954 B12864.144;19209 B12864.120;20661 B12864.89;21177 B12864.174;21391 B12864.91;27792 B12864.122;29911 B12864.93;33549 B12864.123;34398 B12864.95;27801 B12864.124;29920 B12864.97;33550 B12864.125;34406 B12864.99;29921 B12864.126;37501 B12864.101;40385 B12864.127;40564 B12864.103;33099 B12864.128;35460 B12864.172;36146 B12864.175;36397 B12864.173;33544 B12864.130;40383 B12864.109;42114 B12864.131;42352 B12864.111;33565 B12864.132;40397 B12864.113;42117 B12864.133;42361 B12864.115;34407 B12864.134;40569 B12864.117;42365 B12864.135;42891 B12864.119"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10949 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (20758041) 67108864, degreeTerms% "10949 1;10953 -1;20820 -1;21172 -1;21177 -1;21391 -1;33090 -1;33524 -1;33549 -1;34398 -1;33098 -1;33543 -1;33550 -1;34406 -1;35468 -1;40378 -1;40385 -1;40564 -1;35680 -1;36150 -1;36146 -1;36397 -1;36152 -1;42105 -1;42114 -1;42352 -1;36162 -1;42111 -1;42117 -1;42361 -1;36407 -1;42357 -1;42365 -1;42891 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10953 B12864.144;20820 B12864.136;21172 B12864.90;21177 B12864.174;21391 B12864.91;33090 B12864.137;33524 B12864.94;33549 B12864.123;34398 B12864.95;33098 B12864.138;33543 B12864.98;33550 B12864.125;34406 B12864.99;35468 B12864.139;40378 B12864.102;40385 B12864.127;40564 B12864.103;35680 B12864.176;36150 B12864.106;36146 B12864.175;36397 B12864.173;36152 B12864.157;42105 B12864.110;42114 B12864.131;42352 B12864.111;36162 B12864.142;42111 B12864.114;42117 B12864.133;42361 B12864.115;36407 B12864.143;42357 B12864.118;42365 B12864.135;42891 B12864.119"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10949 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-13098145133629380598584135555623) 141976867225561692967630759002112, degreeTerms% "10949 1;10952 -1;19206 -1;27787 -1;27792 -1;29911 -1;33090 -1;33524 -1;33549 -1;34398 -1;20663 -1;29914 -1;29921 -1;37501 -1;35468 -1;40378 -1;40385 -1;40564 -1;21171 -1;33527 -1;33544 -1;40383 -1;36152 -1;42105 -1;42114 -1;42352 -1;21393 -1;34401 -1;34407 -1;40569 -1;36407 -1;42357 -1;42365 -1;42891 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10952 B12864.144;19206 B12864.148;27787 B12864.92;27792 B12864.122;29911 B12864.93;33090 B12864.137;33524 B12864.94;33549 B12864.123;34398 B12864.95;20663 B12864.149;29914 B12864.100;29921 B12864.126;37501 B12864.101;35468 B12864.139;40378 B12864.102;40385 B12864.127;40564 B12864.103;21171 B12864.158;33527 B12864.108;33544 B12864.130;40383 B12864.109;36152 B12864.157;42105 B12864.110;42114 B12864.131;42352 B12864.111;21393 B12864.151;34401 B12864.116;34407 B12864.134;40569 B12864.117;36407 B12864.143;42357 B12864.118;42365 B12864.135;42891 B12864.119"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10949 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-6334205) 33554432, degreeTerms% "10949 1;10951 -1;19220 -1;27795 -1;27801 -1;29920 -1;33098 -1;33543 -1;33550 -1;34406 -1;20663 -1;29914 -1;29921 -1;37501 -1;35468 -1;40378 -1;40385 -1;40564 -1;21183 -1;33561 -1;33565 -1;40397 -1;36162 -1;42111 -1;42117 -1;42361 -1;21393 -1;34401 -1;34407 -1;40569 -1;36407 -1;42357 -1;42365 -1;42891 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10951 B12864.144;19220 B12864.159;27795 B12864.96;27801 B12864.124;29920 B12864.97;33098 B12864.138;33543 B12864.98;33550 B12864.125;34406 B12864.99;20663 B12864.149;29914 B12864.100;29921 B12864.126;37501 B12864.101;35468 B12864.139;40378 B12864.102;40385 B12864.127;40564 B12864.103;21183 B12864.153;33561 B12864.112;33565 B12864.132;40397 B12864.113;36162 B12864.142;42111 B12864.114;42117 B12864.133;42361 B12864.115;21393 B12864.151;34401 B12864.116;34407 B12864.134;40569 B12864.117;36407 B12864.143;42357 B12864.118;42365 B12864.135;42891 B12864.119"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12960
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12976

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10949 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (3720001) 33554432, degreeTerms% "10949 1;10950 -1;20810 -1;33093 -1;33099 -1;35460 -1;35680 -1;36150 -1;36146 -1;36397 -1;21171 -1;33527 -1;33544 -1;40383 -1;36152 -1;42105 -1;42114 -1;42352 -1;21183 -1;33561 -1;33565 -1;40397 -1;36162 -1;42111 -1;42117 -1;42361 -1;21393 -1;34401 -1;34407 -1;40569 -1;36407 -1;42357 -1;42365 -1;42891 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10950 B12864.144;20810 B12864.177;33093 B12864.104;33099 B12864.128;35460 B12864.172;35680 B12864.176;36150 B12864.106;36146 B12864.175;36397 B12864.173;21171 B12864.158;33527 B12864.108;33544 B12864.130;40383 B12864.109;36152 B12864.157;42105 B12864.110;42114 B12864.131;42352 B12864.111;21183 B12864.153;33561 B12864.112;33565 B12864.132;40397 B12864.113;36162 B12864.142;42111 B12864.114;42117 B12864.133;42361 B12864.115;21393 B12864.151;34401 B12864.116;34407 B12864.134;40569 B12864.117;36407 B12864.143;42357 B12864.118;42365 B12864.135;42891 B12864.119"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10956 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (8233239) 67108864, degreeTerms% "10956 1;10961 -1;19207 -1;20664 -1;21173 -1;21394 -1;27797 -2;29931 -2;33548 -2;34410 -2;29936 -1;37508 -1;40384 -1;40570 -1;33109 -1;35455 -1;36140 -1;36394 -1;33574 -2;40409 -2;42116 -2;42367 -2;34415 -1;40582 -1;42386 -1;42892 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10961 B12864.144;19207 B12864.88;20664 B12864.89;21173 B12864.154;21394 B12864.91;27797 B12864.92;29931 B12864.93;33548 B12864.94;34410 B12864.95;27797 B12864.96;29931 B12864.97;33548 B12864.98;34410 B12864.99;29936 B12864.100;37508 B12864.101;40384 B12864.102;40570 B12864.103;33109 B12864.104;35455 B12864.105;36140 B12864.155;36394 B12864.107;33574 B12864.108;40409 B12864.109;42116 B12864.110;42367 B12864.111;33574 B12864.112;40409 B12864.113;42116 B12864.114;42367 B12864.115;34415 B12864.116;40582 B12864.117;42386 B12864.118;42892 B12864.119"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10956 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-5662327) 67108864, degreeTerms% "10956 1;10960 -1;19221 -1;20664 -1;21185 -1;21394 -1;27811 -2;29931 -2;33569 -2;34410 -2;29941 -1;37508 -1;40398 -1;40570 -1;33116 -1;35455 -1;36154 -1;36394 -1;33581 -2;40409 -2;42126 -2;42367 -2;34419 -1;40582 -1;42388 -1;42892 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10960 B12864.144;19221 B12864.120;20664 B12864.89;21185 B12864.121;21394 B12864.91;27811 B12864.178;29931 B12864.93;33569 B12864.123;34410 B12864.95;27811 B12864.124;29931 B12864.97;33569 B12864.125;34410 B12864.99;29941 B12864.126;37508 B12864.101;40398 B12864.127;40570 B12864.103;33116 B12864.128;35455 B12864.105;36154 B12864.129;36394 B12864.107;33581 B12864.130;40409 B12864.109;42126 B12864.169;42367 B12864.111;33581 B12864.132;40409 B12864.113;42126 B12864.133;42367 B12864.115;34419 B12864.134;40582 B12864.117;42388 B12864.135;42892 B12864.119"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10956 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-589168651108502212621006772963219213) 12144133315005644969679264602004652032, degreeTerms% "10956 1;10959 -1;20821 -1;21173 -1;21185 -1;21394 -1;33103 -2;33548 -2;33569 -2;34410 -2;35470 -1;40384 -1;40398 -1;40570 -1;35676 -1;36140 -1;36154 -1;36394 -1;36159 -2;42116 -2;42126 -2;42367 -2;36412 -1;42386 -1;42388 -1;42892 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10959 B12864.144;20821 B12864.136;21173 B12864.154;21185 B12864.121;21394 B12864.91;33103 B12864.137;33548 B12864.94;33569 B12864.123;34410 B12864.95;33103 B12864.138;33548 B12864.98;33569 B12864.125;34410 B12864.99;35470 B12864.139;40384 B12864.102;40398 B12864.127;40570 B12864.103;35676 B12864.156;36140 B12864.155;36154 B12864.129;36394 B12864.107;36159 B12864.157;42116 B12864.110;42126 B12864.169;42367 B12864.111;36159 B12864.179;42116 B12864.114;42126 B12864.133;42367 B12864.115;36412 B12864.143;42386 B12864.118;42388 B12864.135;42892 B12864.119"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10956 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-218337) 2097152, degreeTerms% "10956 1;10958 -1;19223 -1;27797 -1;27811 -1;29931 -1;33103 -1;33548 -1;33569 -1;34410 -1;20669 -1;29936 -1;29941 -1;37508 -1;35470 -1;40384 -1;40398 -1;40570 -1;21179 -1;33574 -1;33581 -1;40409 -1;36159 -1;42116 -1;42126 -1;42367 -1;21397 -1;34415 -1;34419 -1;40582 -1;36412 -1;42386 -1;42388 -1;42892 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10958 B12864.147;19223 B12864.148;27797 B12864.92;27811 B12864.178;29931 B12864.93;33103 B12864.137;33548 B12864.94;33569 B12864.123;34410 B12864.95;20669 B12864.149;29936 B12864.100;29941 B12864.126;37508 B12864.101;35470 B12864.139;40384 B12864.102;40398 B12864.127;40570 B12864.103;21179 B12864.158;33574 B12864.108;33581 B12864.130;40409 B12864.109;36159 B12864.157;42116 B12864.110;42126 B12864.169;42367 B12864.111;21397 B12864.151;34415 B12864.116;34419 B12864.134;40582 B12864.117;36412 B12864.143;42386 B12864.118;42388 B12864.135;42892 B12864.119"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-218337) 2097152, degreeTerms% "10956 1;10958 -1;19223 -1;27797 -1;27811 -1;29931 -1;33103 -1;33548 -1;33569 -1;34410 -1;20669 -1;29936 -1;29941 -1;37508 -1;35470 -1;40384 -1;40398 -1;40570 -1;21179 -1;33574 -1;33581 -1;40409 -1;36159 -1;42116 -1;42126 -1;42367 -1;21397 -1;34415 -1;34419 -1;40582 -1;36412 -1;42386 -1;42388 -1;42892 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10956 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (184734858639503629656148100674031387) 6072066657502822484839632301002326016, degreeTerms% "10956 1;10957 -1;20806 -1;33109 -1;33116 -1;35455 -1;35676 -1;36140 -1;36154 -1;36394 -1;21179 -2;33574 -2;33581 -2;40409 -2;36159 -2;42116 -2;42126 -2;42367 -2;21397 -1;34415 -1;34419 -1;40582 -1;36412 -1;42386 -1;42388 -1;42892 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10957 B12864.144;20806 B12864.152;33109 B12864.104;33116 B12864.128;35455 B12864.105;35676 B12864.156;36140 B12864.155;36154 B12864.129;36394 B12864.107;21179 B12864.158;33574 B12864.108;33581 B12864.130;40409 B12864.109;36159 B12864.157;42116 B12864.110;42126 B12864.169;42367 B12864.111;21179 B12864.180;33574 B12864.112;33581 B12864.132;40409 B12864.113;36159 B12864.179;42116 B12864.114;42126 B12864.133;42367 B12864.115;21397 B12864.151;34415 B12864.116;34419 B12864.134;40582 B12864.117;36412 B12864.143;42386 B12864.118;42388 B12864.135;42892 B12864.119"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10962 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (330559) 67108864, degreeTerms% "10962 1;10966 -1;19210 -1;20666 -1;21178 -1;21395 -1;27802 -2;29932 -2;33551 -2;34411 -2;29938 -1;37509 -1;40386 -1;40571 -1;33111 -1;35458 -1;36145 -1;36396 -1;33576 -2;40410 -2;42118 -2;42368 -2;34417 -1;40583 -1;42387 -1;42893 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10966 B12864.181;19210 B12864.88;20666 B12864.89;21178 B12864.154;21395 B12864.91;27802 B12864.92;29932 B12864.93;33551 B12864.94;34411 B12864.95;27802 B12864.96;29932 B12864.97;33551 B12864.98;34411 B12864.99;29938 B12864.100;37509 B12864.101;40386 B12864.102;40571 B12864.103;33111 B12864.104;35458 B12864.105;36145 B12864.155;36396 B12864.107;33576 B12864.108;40410 B12864.109;42118 B12864.110;42368 B12864.111;33576 B12864.112;40410 B12864.113;42118 B12864.114;42368 B12864.115;34417 B12864.116;40583 B12864.117;42387 B12864.118;42893 B12864.119"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (330559) 67108864, degreeTerms% "10962 1;10966 -1;19210 -1;20666 -1;21178 -1;21395 -1;27802 -2;29932 -2;33551 -2;34411 -2;29938 -1;37509 -1;40386 -1;40571 -1;33111 -1;35458 -1;36145 -1;36396 -1;33576 -2;40410 -2;42118 -2;42368 -2;34417 -1;40583 -1;42387 -1;42893 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10962 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1052129331831139570901563665806761) 659827349225996142231851978836672512, degreeTerms% "10962 1;10965 -1;20822 -1;21178 -2;21395 -1;33104 -2;33551 -4;34411 -2;35471 -1;40386 -2;40571 -1;35677 -1;36145 -2;36396 -1;36160 -2;42118 -4;42368 -2;36413 -1;42387 -2;42893 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10965 B12864.144;20822 B12864.136;21178 B12864.154;21178 B12864.174;21395 B12864.91;33104 B12864.137;33551 B12864.94;33551 B12864.123;34411 B12864.95;33104 B12864.138;33551 B12864.98;33551 B12864.125;34411 B12864.99;35471 B12864.139;40386 B12864.102;40386 B12864.127;40571 B12864.103;35677 B12864.156;36145 B12864.155;36145 B12864.175;36396 B12864.107;36160 B12864.157;42118 B12864.110;42118 B12864.169;42368 B12864.111;36160 B12864.179;42118 B12864.114;42118 B12864.133;42368 B12864.115;36413 B12864.143;42387 B12864.118;42387 B12864.135;42893 B12864.119"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10962 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-286835980882184570989831144293) 10141204801825835211973625643008, degreeTerms% "10962 1;10964 -1;19224 -1;27802 -2;29932 -1;33104 -1;33551 -2;34411 -1;20670 -1;29938 -2;37509 -1;35471 -1;40386 -2;40571 -1;21180 -1;33576 -2;40410 -1;36160 -1;42118 -2;42368 -1;21398 -1;34417 -2;40583 -1;36413 -1;42387 -2;42893 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10964 B12864.182;19224 B12864.148;27802 B12864.92;27802 B12864.178;29932 B12864.93;33104 B12864.137;33551 B12864.94;33551 B12864.123;34411 B12864.95;20670 B12864.149;29938 B12864.100;29938 B12864.126;37509 B12864.101;35471 B12864.139;40386 B12864.102;40386 B12864.127;40571 B12864.103;21180 B12864.158;33576 B12864.108;33576 B12864.130;40410 B12864.109;36160 B12864.157;42118 B12864.110;42118 B12864.169;42368 B12864.111;21398 B12864.151;34417 B12864.116;34417 B12864.134;40583 B12864.117;36413 B12864.143;42387 B12864.118;42387 B12864.135;42893 B12864.119"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1898123) 67108864, degreeTerms% "10962 1;10964 -1;19224 -1;27802 -2;29932 -1;33104 -1;33551 -2;34411 -1;20670 -1;29938 -2;37509 -1;35471 -1;40386 -2;40571 -1;21180 -1;33576 -2;40410 -1;36160 -1;42118 -2;42368 -1;21398 -1;34417 -2;40583 -1;36413 -1;42387 -2;42893 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10962 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (483658417150251270835404223727135501) 13856374333745918986868891555570122752, degreeTerms% "10962 1;10963 -1;20807 -1;33111 -2;35458 -1;35677 -1;36145 -2;36396 -1;21180 -2;33576 -4;40410 -2;36160 -2;42118 -4;42368 -2;21398 -1;34417 -2;40583 -1;36413 -1;42387 -2;42893 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10963 B12864.144;20807 B12864.152;33111 B12864.104;33111 B12864.128;35458 B12864.105;35677 B12864.156;36145 B12864.155;36145 B12864.175;36396 B12864.107;21180 B12864.158;33576 B12864.108;33576 B12864.130;40410 B12864.109;36160 B12864.157;42118 B12864.110;42118 B12864.169;42368 B12864.111;21180 B12864.180;33576 B12864.112;33576 B12864.132;40410 B12864.113;36160 B12864.179;42118 B12864.114;42118 B12864.133;42368 B12864.115;21398 B12864.151;34417 B12864.116;34417 B12864.134;40583 B12864.117;36413 B12864.143;42387 B12864.118;42387 B12864.135;42893 B12864.119"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10967 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1199823) 16777216, degreeTerms% "10967 1;10970 -1;19211 -1;20668 -1;21175 -1;21396 -1;27799 -1;29933 -2;33552 -2;34412 -2;27803 -1;29935 -1;33554 -1;34413 -1;37510 -1;40389 -2;40574 -2;33105 -1;35461 -1;36144 -1;36399 -1;42121 -1;42372 -2;33570 -1;40401 -1;42122 -1;42373 -1;42894 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10970 B12864.87;19211 B12864.88;20668 B12864.89;21175 B12864.154;21396 B12864.91;27799 B12864.92;29933 B12864.93;33552 B12864.94;34412 B12864.95;27803 B12864.96;29935 B12864.97;33554 B12864.98;34413 B12864.99;29933 B12864.100;37510 B12864.101;40389 B12864.102;40574 B12864.103;33105 B12864.104;35461 B12864.105;36144 B12864.155;36399 B12864.107;33552 B12864.108;40389 B12864.109;42121 B12864.110;42372 B12864.111;33570 B12864.112;40401 B12864.113;42122 B12864.114;42373 B12864.115;34412 B12864.116;40574 B12864.117;42372 B12864.118;42894 B12864.119"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10967 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2881525) 16777216, degreeTerms% "10967 1;10969 -1;19222 -1;20668 -1;21184 -1;21396 -1;27803 -1;29933 -1;33570 -1;34412 -1;27812 -1;29935 -2;33572 -2;34413 -2;37510 -1;40401 -2;40574 -2;33107 -1;35461 -1;36157 -1;36399 -1;33554 -1;40389 -1;42122 -1;42372 -1;42129 -1;42373 -2;42894 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10969 B12864.87;19222 B12864.120;20668 B12864.89;21184 B12864.174;21396 B12864.91;27803 B12864.122;29933 B12864.93;33570 B12864.123;34412 B12864.95;27812 B12864.124;29935 B12864.97;33572 B12864.125;34413 B12864.99;29935 B12864.126;37510 B12864.101;40401 B12864.127;40574 B12864.103;33107 B12864.128;35461 B12864.105;36157 B12864.129;36399 B12864.107;33554 B12864.130;40389 B12864.109;42122 B12864.131;42372 B12864.111;33572 B12864.132;40401 B12864.113;42129 B12864.133;42373 B12864.115;34413 B12864.134;40574 B12864.117;42373 B12864.135;42894 B12864.119"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10967 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (994385063106210062878283544248689) 5111167220120220946834707324076032, degreeTerms% "10967 1;10968 -1;20811 -1;21175 -1;21184 -1;21396 -1;33105 -1;33552 -1;33570 -1;34412 -1;33107 -1;33554 -1;33572 -1;34413 -1;35461 -1;40389 -1;40401 -1;40574 -1;35678 -1;36144 -2;36157 -2;36399 -2;42121 -1;42122 -2;42372 -2;42129 -1;42373 -2;42894 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10968 B12864.87;20811 B12864.136;21175 B12864.154;21184 B12864.174;21396 B12864.91;33105 B12864.137;33552 B12864.94;33570 B12864.123;34412 B12864.95;33107 B12864.138;33554 B12864.98;33572 B12864.125;34413 B12864.99;35461 B12864.139;40389 B12864.102;40401 B12864.127;40574 B12864.103;35678 B12864.140;36144 B12864.155;36157 B12864.129;36399 B12864.107;36144 B12864.157;42121 B12864.110;42122 B12864.131;42372 B12864.111;36157 B12864.142;42122 B12864.114;42129 B12864.133;42373 B12864.115;36399 B12864.143;42372 B12864.118;42373 B12864.135;42894 B12864.119"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12976
end
