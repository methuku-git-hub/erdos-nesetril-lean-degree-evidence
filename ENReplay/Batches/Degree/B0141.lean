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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09024
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956
public import ENReplay.Keys.P015
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows09024

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07564 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (2230403) 67108864, degreeTerms% "07564 1;07566 -1;18962 -1;20135 -1;19947 -1;20486 -1;23648 -1;23776 -1;23791 -1;23965 -1;27757 -2;29109 -2;27952 -2;29385 -2;33305 -2;33385 -2;33412 -2;33944 -2;35676 -1;35898 -1;35719 -1;35953 -1;36154 -1;36198 -1;36209 -1;36240 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07566 B09024.0;18962 B09024.1;20135 B09024.2;19947 B09024.3;20486 B09024.4;23648 B09024.5;23776 B09024.6;23791 B09024.7;23965 B09024.8;27757 B09024.9;29109 B09024.10;27952 B09024.11;29385 B09024.12;33305 B09024.13;33385 B09024.14;33412 B09024.15;33944 B09024.16;27757 B09024.17;29109 B09024.18;27952 B09024.19;29385 B09024.20;33305 B09024.21;33385 B09024.22;33412 B09024.23;33944 B09024.24;35676 B09024.25;35898 B09024.26;35719 B09024.27;35953 B09024.28;36154 B09024.29;36198 B09024.30;36209 B09024.31;36240 B09024.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07564 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1675279) 33554432, degreeTerms% "07564 1;07565 -1;24635 -1;24895 -1;24921 -1;25438 -1;27773 -1;27944 -1;29092 -1;29368 -1;27757 -1;29109 -1;27952 -1;29385 -1;33305 -1;33385 -1;33412 -1;33944 -1;29675 -1;34934 -1;34948 -1;35202 -1;35671 -1;35692 -1;35881 -1;35918 -1;35676 -1;35898 -1;35719 -1;35953 -1;36154 -1;36198 -1;36209 -1;36240 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07565 B09024.33;24635 B09024.34;24895 B09024.35;24921 B09024.36;25438 B09024.37;27773 B09024.38;27944 B09024.39;29092 B09024.40;29368 B09024.41;27757 B09024.9;29109 B09024.10;27952 B09024.11;29385 B09024.12;33305 B09024.13;33385 B09024.14;33412 B09024.15;33944 B09024.16;29675 B09024.42;34934 B09024.43;34948 B09024.44;35202 B09024.45;35671 B09024.46;35692 B09024.47;35881 B09024.48;35918 B09024.49;35676 B09024.25;35898 B09024.26;35719 B09024.27;35953 B09024.28;36154 B09024.29;36198 B09024.30;36209 B09024.31;36240 B09024.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (1675279) 33554432, degreeTerms% "07564 1;07565 -1;24635 -1;24895 -1;24921 -1;25438 -1;27773 -1;27944 -1;29092 -1;29368 -1;27757 -1;29109 -1;27952 -1;29385 -1;33305 -1;33385 -1;33412 -1;33944 -1;29675 -1;34934 -1;34948 -1;35202 -1;35671 -1;35692 -1;35881 -1;35918 -1;35676 -1;35898 -1;35719 -1;35953 -1;36154 -1;36198 -1;36209 -1;36240 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07570 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (450991) 16777216, degreeTerms% "07570 1;07576 -1;17112 -1;17543 -1;19942 -1;20472 -1;20137 -1;20488 -1;23778 -1;23966 -1;24887 -1;25430 -1;27937 -1;29359 -1;29111 -1;29387 -1;33386 -1;33945 -1;24897 -1;25439 -1;27945 -1;29369 -1;29112 -1;29388 -1;33387 -1;33946 -1;34935 -1;35203 -1;35693 -1;35919 -1;35899 -1;35954 -1;36199 -1;36241 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07576 B09024.0;17112 B09024.50;17543 B09024.51;19942 B09024.52;20472 B09024.53;20137 B09024.2;20488 B09024.4;23778 B09024.6;23966 B09024.8;24887 B09024.35;25430 B09024.37;27937 B09024.54;29359 B09024.41;29111 B09024.10;29387 B09024.12;33386 B09024.14;33945 B09024.16;24897 B09024.55;25439 B09024.56;27945 B09024.57;29369 B09024.58;29112 B09024.18;29388 B09024.20;33387 B09024.22;33946 B09024.24;34935 B09024.43;35203 B09024.45;35693 B09024.47;35919 B09024.49;35899 B09024.26;35954 B09024.28;36199 B09024.30;36241 B09024.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07570 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (5418349) 67108864, degreeTerms% "07570 1;07575 -1;17129 -1;17543 -1;20156 -1;20472 -1;19948 -1;20488 -1;23792 -1;23966 -1;24917 -1;25430 -1;29083 -1;29359 -1;27953 -1;29387 -1;33413 -1;33945 -1;24922 -1;25439 -1;29093 -1;29369 -1;27954 -1;29388 -1;33414 -1;33946 -1;34949 -1;35203 -1;35882 -1;35919 -1;35720 -1;35954 -1;36210 -1;36241 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07575 B09024.0;17129 B09024.59;17543 B09024.51;20156 B09024.60;20472 B09024.53;19948 B09024.3;20488 B09024.4;23792 B09024.7;23966 B09024.8;24917 B09024.36;25430 B09024.37;29083 B09024.40;29359 B09024.41;27953 B09024.11;29387 B09024.12;33413 B09024.15;33945 B09024.16;24922 B09024.61;25439 B09024.56;29093 B09024.62;29369 B09024.58;27954 B09024.19;29388 B09024.20;33414 B09024.23;33946 B09024.24;34949 B09024.44;35203 B09024.45;35882 B09024.48;35919 B09024.49;35720 B09024.27;35954 B09024.28;36210 B09024.31;36241 B09024.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07570 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (256496186141426145854776611142484567) 1732046791718239873358611444446265344, degreeTerms% "07570 1;07574 -1;18979 -1;19942 -1;20156 -1;20472 -1;23649 -1;23778 -1;23792 -1;23966 -1;27759 -1;27937 -1;29083 -1;29359 -1;33306 -1;33386 -1;33413 -1;33945 -1;27767 -1;27945 -1;29093 -1;29369 -1;33307 -1;33387 -1;33414 -1;33946 -1;35672 -1;35693 -1;35882 -1;35919 -1;36155 -1;36199 -1;36210 -1;36241 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07574 B09024.0;18979 B09024.63;19942 B09024.52;20156 B09024.60;20472 B09024.53;23649 B09024.5;23778 B09024.6;23792 B09024.7;23966 B09024.8;27759 B09024.38;27937 B09024.54;29083 B09024.40;29359 B09024.41;33306 B09024.13;33386 B09024.14;33413 B09024.15;33945 B09024.16;27767 B09024.64;27945 B09024.57;29093 B09024.62;29369 B09024.58;33307 B09024.21;33387 B09024.22;33414 B09024.23;33946 B09024.24;35672 B09024.46;35693 B09024.47;35882 B09024.48;35919 B09024.49;36155 B09024.29;36199 B09024.30;36210 B09024.31;36241 B09024.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07570 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1521691) 33554432, degreeTerms% "07570 1;07573 -1;18967 -1;20137 -1;19948 -1;20488 -1;23649 -1;23778 -1;23792 -1;23966 -1;27763 -1;29111 -1;27953 -1;29387 -1;33306 -1;33386 -1;33413 -1;33945 -1;27765 -1;29112 -1;27954 -1;29388 -1;33307 -1;33387 -1;33414 -1;33946 -1;35679 -1;35899 -1;35720 -1;35954 -1;36155 -1;36199 -1;36210 -1;36241 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07573 B09024.0;18967 B09024.1;20137 B09024.2;19948 B09024.3;20488 B09024.4;23649 B09024.5;23778 B09024.6;23792 B09024.7;23966 B09024.8;27763 B09024.9;29111 B09024.10;27953 B09024.11;29387 B09024.12;33306 B09024.13;33386 B09024.14;33413 B09024.15;33945 B09024.16;27765 B09024.17;29112 B09024.18;27954 B09024.19;29388 B09024.20;33307 B09024.21;33387 B09024.22;33414 B09024.23;33946 B09024.24;35679 B09024.25;35899 B09024.26;35720 B09024.27;35954 B09024.28;36155 B09024.29;36199 B09024.30;36210 B09024.31;36241 B09024.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07570 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1900995) 8388608, degreeTerms% "07570 1;07572 -1;24628 -1;24887 -1;24917 -1;25430 -1;27759 -1;27937 -1;29083 -1;29359 -1;27763 -1;29111 -1;27953 -1;29387 -1;33306 -1;33386 -1;33413 -1;33945 -1;29668 -1;34935 -1;34949 -1;35203 -1;35672 -1;35693 -1;35882 -1;35919 -1;35679 -1;35899 -1;35720 -1;35954 -1;36155 -1;36199 -1;36210 -1;36241 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07572 B09024.0;24628 B09024.34;24887 B09024.35;24917 B09024.36;25430 B09024.37;27759 B09024.38;27937 B09024.54;29083 B09024.40;29359 B09024.41;27763 B09024.9;29111 B09024.10;27953 B09024.11;29387 B09024.12;33306 B09024.13;33386 B09024.14;33413 B09024.15;33945 B09024.16;29668 B09024.65;34935 B09024.43;34949 B09024.44;35203 B09024.45;35672 B09024.46;35693 B09024.47;35882 B09024.48;35919 B09024.49;35679 B09024.25;35899 B09024.26;35720 B09024.27;35954 B09024.28;36155 B09024.29;36199 B09024.30;36210 B09024.31;36241 B09024.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07570 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (13096085) 67108864, degreeTerms% "07570 1;07571 -1;24636 -1;24897 -1;24922 -1;25439 -1;27767 -1;27945 -1;29093 -1;29369 -1;27765 -1;29112 -1;27954 -1;29388 -1;33307 -1;33387 -1;33414 -1;33946 -1;29668 -1;34935 -1;34949 -1;35203 -1;35672 -1;35693 -1;35882 -1;35919 -1;35679 -1;35899 -1;35720 -1;35954 -1;36155 -1;36199 -1;36210 -1;36241 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07571 B09024.0;24636 B09024.66;24897 B09024.55;24922 B09024.61;25439 B09024.56;27767 B09024.64;27945 B09024.57;29093 B09024.62;29369 B09024.58;27765 B09024.17;29112 B09024.18;27954 B09024.19;29388 B09024.20;33307 B09024.21;33387 B09024.22;33414 B09024.23;33946 B09024.24;29668 B09024.65;34935 B09024.43;34949 B09024.44;35203 B09024.45;35672 B09024.46;35693 B09024.47;35882 B09024.48;35919 B09024.49;35679 B09024.25;35899 B09024.26;35720 B09024.27;35954 B09024.28;36155 B09024.29;36199 B09024.30;36210 B09024.31;36241 B09024.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07577 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (592277316419517192267289449441) 20282409603651670423947251286016, degreeTerms% "07577 1;07580 -1;17114 -1;17544 -1;19943 -1;20473 -2;20138 -1;23779 -1;23967 -1;24899 -2;25440 -2;27946 -2;29370 -4;29094 -2;33388 -2;33947 -2;34936 -1;35204 -1;35696 -1;35923 -2;35884 -1;36200 -1;36242 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07580 B09024.67;17114 B09024.50;17544 B09024.51;19943 B09024.52;20473 B09024.53;20138 B09024.2;20473 B09024.4;23779 B09024.6;23967 B09024.8;24899 B09024.35;25440 B09024.37;27946 B09024.39;29370 B09024.41;29094 B09024.10;29370 B09024.12;33388 B09024.14;33947 B09024.16;24899 B09024.55;25440 B09024.56;27946 B09024.57;29370 B09024.58;29094 B09024.18;29370 B09024.20;33388 B09024.22;33947 B09024.24;34936 B09024.43;35204 B09024.45;35696 B09024.47;35923 B09024.49;35884 B09024.26;35923 B09024.28;36200 B09024.30;36242 B09024.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07577 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1959681) 67108864, degreeTerms% "07577 1;07580 -1;17114 -1;17544 -1;20138 -1;20473 -2;19943 -1;23779 -1;23967 -1;24899 -2;25440 -2;29094 -2;29370 -4;27946 -2;33388 -2;33947 -2;34936 -1;35204 -1;35884 -1;35923 -2;35696 -1;36200 -1;36242 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07580 B09024.67;17114 B09024.50;17544 B09024.51;19943 B09024.52;20473 B09024.53;20138 B09024.2;20473 B09024.4;23779 B09024.6;23967 B09024.8;24899 B09024.35;25440 B09024.37;27946 B09024.39;29370 B09024.41;29094 B09024.10;29370 B09024.12;33388 B09024.14;33947 B09024.16;24899 B09024.55;25440 B09024.56;27946 B09024.57;29370 B09024.58;29094 B09024.18;29370 B09024.20;33388 B09024.22;33947 B09024.24;34936 B09024.43;35204 B09024.45;35696 B09024.47;35923 B09024.49;35884 B09024.26;35923 B09024.28;36200 B09024.30;36242 B09024.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07577 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (259497) 16777216, degreeTerms% "07577 1;07579 -1;18966 -1;19943 -1;20138 -1;20473 -1;23650 -1;23779 -2;23967 -1;27762 -2;27946 -2;29094 -2;29370 -2;33308 -2;33388 -4;33947 -2;35673 -1;35696 -1;35884 -1;35923 -1;36156 -1;36200 -2;36242 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07579 B09024.67;18966 B09024.63;19943 B09024.52;20138 B09024.60;20473 B09024.53;23650 B09024.5;23779 B09024.6;23779 B09024.7;23967 B09024.8;27762 B09024.68;27946 B09024.39;29094 B09024.40;29370 B09024.41;33308 B09024.13;33388 B09024.14;33388 B09024.15;33947 B09024.16;27762 B09024.69;27946 B09024.57;29094 B09024.62;29370 B09024.58;33308 B09024.21;33388 B09024.22;33388 B09024.23;33947 B09024.24;35673 B09024.46;35696 B09024.47;35884 B09024.48;35923 B09024.49;36156 B09024.29;36200 B09024.30;36200 B09024.31;36242 B09024.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07577 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (259497) 16777216, degreeTerms% "07577 1;07579 -1;18966 -1;20138 -1;19943 -1;20473 -1;23650 -1;23779 -2;23967 -1;27762 -2;29094 -2;27946 -2;29370 -2;33308 -2;33388 -4;33947 -2;35673 -1;35884 -1;35696 -1;35923 -1;36156 -1;36200 -2;36242 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07579 B09024.67;18966 B09024.63;19943 B09024.52;20138 B09024.60;20473 B09024.53;23650 B09024.5;23779 B09024.6;23779 B09024.7;23967 B09024.8;27762 B09024.68;27946 B09024.39;29094 B09024.40;29370 B09024.41;33308 B09024.13;33388 B09024.14;33388 B09024.15;33947 B09024.16;27762 B09024.69;27946 B09024.57;29094 B09024.62;29370 B09024.58;33308 B09024.21;33388 B09024.22;33388 B09024.23;33947 B09024.24;35673 B09024.46;35696 B09024.47;35884 B09024.48;35923 B09024.49;36156 B09024.29;36200 B09024.30;36200 B09024.31;36242 B09024.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07577 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-10397857722331222752332822351) 10141204801825835211973625643008, degreeTerms% "07577 1;07578 -1;24637 -1;24899 -2;25440 -1;27762 -2;27946 -2;29094 -2;29370 -2;33308 -1;33388 -2;33947 -1;29676 -1;34936 -2;35204 -1;35673 -2;35696 -2;35884 -2;35923 -2;36156 -1;36200 -2;36242 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07578 B09024.33;24637 B09024.34;24899 B09024.35;24899 B09024.36;25440 B09024.37;27762 B09024.68;27946 B09024.39;29094 B09024.40;29370 B09024.41;27762 B09024.9;29094 B09024.10;27946 B09024.11;29370 B09024.12;33308 B09024.13;33388 B09024.14;33388 B09024.15;33947 B09024.16;29676 B09024.65;34936 B09024.43;34936 B09024.44;35204 B09024.45;35673 B09024.46;35696 B09024.47;35884 B09024.48;35923 B09024.49;35673 B09024.70;35884 B09024.26;35696 B09024.27;35923 B09024.28;36156 B09024.29;36200 B09024.30;36200 B09024.31;36242 B09024.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-34403) 33554432, degreeTerms% "07577 1;07578 -1;24637 -1;24899 -2;25440 -1;27762 -2;27946 -2;29094 -2;29370 -2;33308 -1;33388 -2;33947 -1;29676 -1;34936 -2;35204 -1;35673 -2;35696 -2;35884 -2;35923 -2;36156 -1;36200 -2;36242 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07581 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1889863603506561617872234858529327) 15333501660360662840504121972228096, degreeTerms% "07581 1;07587 -1;17115 -1;17545 -1;19944 -1;20475 -1;20139 -1;20480 -1;23780 -1;23968 -1;24898 -1;25432 -1;27947 -1;29372 -1;29085 -1;29361 -1;33389 -1;33948 -1;24900 -1;25441 -1;27948 -1;29373 -1;29102 -1;29378 -1;33390 -1;33949 -1;34937 -1;35205 -1;35697 -1;35924 -1;35890 -1;35932 -1;36201 -1;36243 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07587 B09024.0;17115 B09024.50;17545 B09024.51;19944 B09024.52;20475 B09024.53;20139 B09024.2;20480 B09024.4;23780 B09024.6;23968 B09024.8;24898 B09024.35;25432 B09024.71;27947 B09024.39;29372 B09024.41;29085 B09024.10;29361 B09024.12;33389 B09024.14;33948 B09024.16;24900 B09024.55;25441 B09024.56;27948 B09024.57;29373 B09024.58;29102 B09024.18;29378 B09024.20;33390 B09024.22;33949 B09024.24;34937 B09024.43;35205 B09024.45;35697 B09024.47;35924 B09024.49;35890 B09024.26;35932 B09024.28;36201 B09024.30;36243 B09024.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09024
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09040

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07581 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-637995703162121860826355070729403) 5111167220120220946834707324076032, degreeTerms% "07581 1;07586 -1;17120 -1;17545 -1;20150 -1;20475 -1;19943 -1;20480 -1;23786 -1;23968 -1;24891 -1;25432 -1;29096 -1;29372 -1;27938 -1;29361 -1;33397 -1;33948 -1;24912 -1;25441 -1;29097 -1;29373 -1;27946 -1;29378 -1;33405 -1;33949 -1;34942 -1;35205 -1;35885 -1;35924 -1;35704 -1;35932 -1;36205 -1;36243 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07586 B09024.0;17120 B09024.59;17545 B09024.51;20150 B09024.60;20475 B09024.53;19943 B09024.72;20480 B09024.4;23786 B09024.7;23968 B09024.8;24891 B09024.36;25432 B09024.71;29096 B09024.40;29372 B09024.41;27938 B09024.73;29361 B09024.12;33397 B09024.15;33948 B09024.16;24912 B09024.61;25441 B09024.56;29097 B09024.62;29373 B09024.58;27946 B09024.74;29378 B09024.20;33405 B09024.23;33949 B09024.24;34942 B09024.44;35205 B09024.45;35885 B09024.48;35924 B09024.49;35704 B09024.27;35932 B09024.28;36205 B09024.31;36243 B09024.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07581 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (273160701655411275471850725243017) 7666750830180331420252060986114048, degreeTerms% "07581 1;07585 -1;18983 -1;19944 -1;20150 -1;20475 -1;23651 -1;23780 -1;23786 -1;23968 -1;27775 -1;27947 -1;29096 -1;29372 -1;33309 -1;33389 -1;33397 -1;33948 -1;27776 -1;27948 -1;29097 -1;29373 -1;33310 -1;33390 -1;33405 -1;33949 -1;35674 -1;35697 -1;35885 -1;35924 -1;36157 -1;36201 -1;36205 -1;36243 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07585 B09024.0;18983 B09024.63;19944 B09024.52;20150 B09024.60;20475 B09024.53;23651 B09024.5;23780 B09024.6;23786 B09024.7;23968 B09024.8;27775 B09024.38;27947 B09024.39;29096 B09024.40;29372 B09024.41;33309 B09024.13;33389 B09024.14;33397 B09024.15;33948 B09024.16;27776 B09024.64;27948 B09024.57;29097 B09024.62;29373 B09024.58;33310 B09024.21;33390 B09024.22;33405 B09024.23;33949 B09024.24;35674 B09024.46;35697 B09024.47;35885 B09024.48;35924 B09024.49;36157 B09024.29;36201 B09024.30;36205 B09024.31;36243 B09024.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07581 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-198996241024151988522222084576145) 5111167220120220946834707324076032, degreeTerms% "07581 1;07584 -1;18965 -1;20139 -1;19943 -1;20480 -1;23651 -1;23780 -1;23786 -1;23968 -1;27760 -1;29085 -1;27938 -1;29361 -1;33309 -1;33389 -1;33397 -1;33948 -1;27761 -1;29102 -1;27946 -1;29378 -1;33310 -1;33390 -1;33405 -1;33949 -1;35678 -1;35890 -1;35704 -1;35932 -1;36157 -1;36201 -1;36205 -1;36243 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07584 B09024.0;18965 B09024.1;20139 B09024.2;19943 B09024.72;20480 B09024.4;23651 B09024.5;23780 B09024.6;23786 B09024.7;23968 B09024.8;27760 B09024.75;29085 B09024.10;27938 B09024.73;29361 B09024.12;33309 B09024.13;33389 B09024.14;33397 B09024.15;33948 B09024.16;27761 B09024.17;29102 B09024.18;27946 B09024.74;29378 B09024.20;33310 B09024.21;33390 B09024.22;33405 B09024.23;33949 B09024.24;35678 B09024.25;35890 B09024.26;35704 B09024.27;35932 B09024.28;36157 B09024.29;36201 B09024.30;36205 B09024.31;36243 B09024.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07581 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (6202845) 33554432, degreeTerms% "07581 1;07583 -1;24631 -1;24898 -1;24891 -1;25432 -1;27775 -1;27947 -1;29096 -1;29372 -1;27760 -1;29085 -1;27938 -1;29361 -1;33309 -1;33389 -1;33397 -1;33948 -1;29667 -1;34937 -1;34942 -1;35205 -1;35674 -1;35697 -1;35885 -1;35924 -1;35678 -1;35890 -1;35704 -1;35932 -1;36157 -1;36201 -1;36205 -1;36243 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07583 B09024.0;24631 B09024.76;24898 B09024.35;24891 B09024.36;25432 B09024.71;27775 B09024.38;27947 B09024.39;29096 B09024.40;29372 B09024.41;27760 B09024.75;29085 B09024.10;27938 B09024.73;29361 B09024.12;33309 B09024.13;33389 B09024.14;33397 B09024.15;33948 B09024.16;29667 B09024.42;34937 B09024.43;34942 B09024.44;35205 B09024.45;35674 B09024.46;35697 B09024.47;35885 B09024.48;35924 B09024.49;35678 B09024.25;35890 B09024.26;35704 B09024.27;35932 B09024.28;36157 B09024.29;36201 B09024.30;36205 B09024.31;36243 B09024.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07581 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1675371) 8388608, degreeTerms% "07581 1;07582 -1;24638 -1;24900 -1;24912 -1;25441 -1;27776 -1;27948 -1;29097 -1;29373 -1;27761 -1;29102 -1;27946 -1;29378 -1;33310 -1;33390 -1;33405 -1;33949 -1;29667 -1;34937 -1;34942 -1;35205 -1;35674 -1;35697 -1;35885 -1;35924 -1;35678 -1;35890 -1;35704 -1;35932 -1;36157 -1;36201 -1;36205 -1;36243 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07582 B09024.0;24638 B09024.66;24900 B09024.55;24912 B09024.61;25441 B09024.56;27776 B09024.64;27948 B09024.57;29097 B09024.62;29373 B09024.58;27761 B09024.17;29102 B09024.18;27946 B09024.74;29378 B09024.20;33310 B09024.21;33390 B09024.22;33405 B09024.23;33949 B09024.24;29667 B09024.42;34937 B09024.43;34942 B09024.44;35205 B09024.45;35674 B09024.46;35697 B09024.47;35885 B09024.48;35924 B09024.49;35678 B09024.25;35890 B09024.26;35704 B09024.27;35932 B09024.28;36157 B09024.29;36201 B09024.30;36205 B09024.31;36243 B09024.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07588 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-834711) 67108864, degreeTerms% "07588 1;07593 -1;17116 -1;17546 -1;19945 -1;20477 -1;20140 -1;20490 -1;23781 -1;23971 -1;24902 -2;25442 -2;27950 -2;29375 -2;29114 -2;29390 -2;33394 -2;33953 -2;34939 -1;35207 -1;35698 -1;35925 -1;35902 -1;35955 -1;36202 -1;36244 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07593 B09024.0;17116 B09024.50;17546 B09024.51;19945 B09024.52;20477 B09024.53;20140 B09024.2;20490 B09024.4;23781 B09024.6;23971 B09024.8;24902 B09024.35;25442 B09024.37;27950 B09024.39;29375 B09024.41;29114 B09024.10;29390 B09024.12;33394 B09024.14;33953 B09024.16;24902 B09024.55;25442 B09024.56;27950 B09024.57;29375 B09024.58;29114 B09024.18;29390 B09024.20;33394 B09024.22;33953 B09024.24;34939 B09024.43;35207 B09024.45;35698 B09024.47;35925 B09024.49;35902 B09024.26;35955 B09024.28;36202 B09024.30;36244 B09024.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07588 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-94133870736973747708858269292906801) 6928187166872959493434445777785061376, degreeTerms% "07588 1;07592 -1;17130 -1;17546 -1;20157 -1;20477 -1;19948 -1;20490 -1;23793 -1;23971 -1;24924 -2;25442 -2;29099 -2;29375 -2;27954 -2;29390 -2;33418 -2;33953 -2;34951 -1;35207 -1;35886 -1;35925 -1;35721 -1;35955 -1;36211 -1;36244 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07592 B09024.0;17130 B09024.59;17546 B09024.51;20157 B09024.60;20477 B09024.53;19948 B09024.72;20490 B09024.4;23793 B09024.7;23971 B09024.8;24924 B09024.36;25442 B09024.37;29099 B09024.40;29375 B09024.41;27954 B09024.73;29390 B09024.12;33418 B09024.15;33953 B09024.16;24924 B09024.61;25442 B09024.56;29099 B09024.62;29375 B09024.58;27954 B09024.74;29390 B09024.20;33418 B09024.23;33953 B09024.24;34951 B09024.44;35207 B09024.45;35886 B09024.48;35925 B09024.49;35721 B09024.27;35955 B09024.28;36211 B09024.31;36244 B09024.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07588 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-4473917) 16777216, degreeTerms% "07588 1;07591 -1;18971 -1;19945 -1;20157 -1;20477 -1;23652 -1;23781 -1;23793 -1;23971 -1;27774 -2;27950 -2;29099 -2;29375 -2;33314 -2;33394 -2;33418 -2;33953 -2;35675 -1;35698 -1;35886 -1;35925 -1;36158 -1;36202 -1;36211 -1;36244 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07591 B09024.0;18971 B09024.63;19945 B09024.52;20157 B09024.60;20477 B09024.53;23652 B09024.5;23781 B09024.6;23793 B09024.7;23971 B09024.8;27774 B09024.38;27950 B09024.39;29099 B09024.40;29375 B09024.41;33314 B09024.13;33394 B09024.14;33418 B09024.15;33953 B09024.16;27774 B09024.64;27950 B09024.57;29099 B09024.62;29375 B09024.58;33314 B09024.21;33394 B09024.22;33418 B09024.23;33953 B09024.24;35675 B09024.77;35698 B09024.47;35886 B09024.48;35925 B09024.49;36158 B09024.29;36202 B09024.30;36211 B09024.31;36244 B09024.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07588 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (868378218149546327647336603616175739) 13856374333745918986868891555570122752, degreeTerms% "07588 1;07590 -1;18963 -1;20140 -1;19948 -1;20490 -1;23652 -1;23781 -1;23793 -1;23971 -1;27759 -2;29114 -2;27954 -2;29390 -2;33314 -2;33394 -2;33418 -2;33953 -2;35672 -1;35902 -1;35721 -1;35955 -1;36158 -1;36202 -1;36211 -1;36244 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07590 B09024.0;18963 B09024.1;20140 B09024.2;19948 B09024.72;20490 B09024.4;23652 B09024.5;23781 B09024.6;23793 B09024.7;23971 B09024.8;27759 B09024.9;29114 B09024.10;27954 B09024.73;29390 B09024.12;33314 B09024.13;33394 B09024.14;33418 B09024.15;33953 B09024.16;27759 B09024.17;29114 B09024.18;27954 B09024.74;29390 B09024.20;33314 B09024.21;33394 B09024.22;33418 B09024.23;33953 B09024.24;35672 B09024.25;35902 B09024.26;35721 B09024.27;35955 B09024.28;36158 B09024.29;36202 B09024.30;36211 B09024.31;36244 B09024.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07588 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (823028875952282051862598487275) 10141204801825835211973625643008, degreeTerms% "07588 1;07589 -1;24640 -1;24902 -1;24924 -1;25442 -1;27774 -1;27950 -1;29099 -1;29375 -1;27759 -1;29114 -1;27954 -1;29390 -1;33314 -1;33394 -1;33418 -1;33953 -1;29674 -1;34939 -1;34951 -1;35207 -1;35675 -1;35698 -1;35886 -1;35925 -1;35672 -1;35902 -1;35721 -1;35955 -1;36158 -1;36202 -1;36211 -1;36244 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07589 B09024.33;24640 B09024.34;24902 B09024.35;24924 B09024.36;25442 B09024.37;27774 B09024.38;27950 B09024.39;29099 B09024.40;29375 B09024.41;27759 B09024.9;29114 B09024.10;27954 B09024.73;29390 B09024.12;33314 B09024.13;33394 B09024.14;33418 B09024.15;33953 B09024.16;29674 B09024.42;34939 B09024.43;34951 B09024.44;35207 B09024.45;35675 B09024.77;35698 B09024.47;35886 B09024.48;35925 B09024.49;35672 B09024.25;35902 B09024.26;35721 B09024.27;35955 B09024.28;36158 B09024.29;36202 B09024.30;36211 B09024.31;36244 B09024.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (1361587) 16777216, degreeTerms% "07588 1;07589 -1;24640 -1;24902 -1;24924 -1;25442 -1;27774 -1;27950 -1;29099 -1;29375 -1;27759 -1;29114 -1;27954 -1;29390 -1;33314 -1;33394 -1;33418 -1;33953 -1;29674 -1;34939 -1;34951 -1;35207 -1;35675 -1;35698 -1;35886 -1;35925 -1;35672 -1;35902 -1;35721 -1;35955 -1;36158 -1;36202 -1;36211 -1;36244 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07594 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1486251) 16777216, degreeTerms% "07594 1;07600 -1;17117 -1;17547 -1;19940 -1;20478 -1;20148 -1;20495 -1;23784 -1;23972 -1;24886 -1;25428 -1;27934 -1;29358 -1;29122 -1;29398 -1;33395 -1;33954 -1;24910 -1;25444 -1;27944 -1;29377 -1;29127 -1;29403 -1;33404 -1;33962 -1;34940 -1;35208 -1;35699 -1;35926 -1;35903 -1;35956 -1;36203 -1;36245 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07600 B09024.0;17117 B09024.50;17547 B09024.51;19940 B09024.78;20478 B09024.53;20148 B09024.2;20495 B09024.4;23784 B09024.6;23972 B09024.8;24886 B09024.35;25428 B09024.37;27934 B09024.54;29358 B09024.41;29122 B09024.10;29398 B09024.12;33395 B09024.14;33954 B09024.16;24910 B09024.55;25444 B09024.56;27944 B09024.79;29377 B09024.58;29127 B09024.18;29403 B09024.20;33404 B09024.22;33962 B09024.24;34940 B09024.43;35208 B09024.45;35699 B09024.47;35926 B09024.49;35903 B09024.26;35956 B09024.28;36203 B09024.30;36245 B09024.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07594 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (71673) 2097152, degreeTerms% "07594 1;07599 -1;17131 -1;17547 -1;20159 -1;20478 -1;19949 -1;20495 -1;23795 -1;23972 -1;24916 -1;25428 -1;29082 -1;29358 -1;27956 -1;29398 -1;33419 -1;33954 -1;24925 -1;25444 -1;29101 -1;29377 -1;27961 -1;29403 -1;33425 -1;33962 -1;34952 -1;35208 -1;35887 -1;35926 -1;35722 -1;35956 -1;36212 -1;36245 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07599 B09024.0;17131 B09024.59;17547 B09024.51;20159 B09024.60;20478 B09024.53;19949 B09024.3;20495 B09024.4;23795 B09024.7;23972 B09024.8;24916 B09024.36;25428 B09024.37;29082 B09024.40;29358 B09024.41;27956 B09024.11;29398 B09024.12;33419 B09024.15;33954 B09024.16;24925 B09024.61;25444 B09024.56;29101 B09024.62;29377 B09024.58;27961 B09024.19;29403 B09024.20;33425 B09024.23;33962 B09024.24;34952 B09024.44;35208 B09024.45;35887 B09024.48;35926 B09024.49;35722 B09024.27;35956 B09024.28;36212 B09024.31;36245 B09024.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07594 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-707700467832989917938314391187771217) 24288266630011289939358529204009304064, degreeTerms% "07594 1;07598 -1;18977 -1;19940 -1;20159 -1;20478 -1;23655 -1;23784 -1;23795 -1;23972 -1;27757 -1;27934 -1;29082 -1;29358 -1;33315 -1;33395 -1;33419 -1;33954 -1;27766 -1;27944 -1;29101 -1;29377 -1;33323 -1;33404 -1;33425 -1;33962 -1;35676 -1;35699 -1;35887 -1;35926 -1;36159 -1;36203 -1;36212 -1;36245 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07598 B09024.0;18977 B09024.63;19940 B09024.78;20159 B09024.60;20478 B09024.53;23655 B09024.5;23784 B09024.6;23795 B09024.7;23972 B09024.8;27757 B09024.38;27934 B09024.54;29082 B09024.40;29358 B09024.41;33315 B09024.13;33395 B09024.14;33419 B09024.15;33954 B09024.16;27766 B09024.64;27944 B09024.79;29101 B09024.62;29377 B09024.58;33323 B09024.21;33404 B09024.22;33425 B09024.23;33962 B09024.24;35676 B09024.46;35699 B09024.47;35887 B09024.48;35926 B09024.49;36159 B09024.29;36203 B09024.30;36212 B09024.31;36245 B09024.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07594 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (851464298904665829877415990747289445) 12144133315005644969679264602004652032, degreeTerms% "07594 1;07597 -1;18984 -1;20148 -1;19949 -1;20495 -1;23655 -1;23784 -1;23795 -1;23972 -1;27778 -1;29122 -1;27956 -1;29398 -1;33315 -1;33395 -1;33419 -1;33954 -1;27780 -1;29127 -1;27961 -1;29403 -1;33323 -1;33404 -1;33425 -1;33962 -1;35681 -1;35903 -1;35722 -1;35956 -1;36159 -1;36203 -1;36212 -1;36245 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07597 B09024.0;18984 B09024.1;20148 B09024.2;19949 B09024.3;20495 B09024.4;23655 B09024.5;23784 B09024.6;23795 B09024.7;23972 B09024.8;27778 B09024.75;29122 B09024.10;27956 B09024.11;29398 B09024.12;33315 B09024.13;33395 B09024.14;33419 B09024.15;33954 B09024.16;27780 B09024.80;29127 B09024.18;27961 B09024.19;29403 B09024.20;33323 B09024.21;33404 B09024.22;33425 B09024.23;33962 B09024.24;35681 B09024.25;35903 B09024.26;35722 B09024.27;35956 B09024.28;36159 B09024.29;36203 B09024.30;36212 B09024.31;36245 B09024.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07594 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (3047427) 16777216, degreeTerms% "07594 1;07596 -1;24627 -1;24886 -1;24916 -1;25428 -1;27757 -1;27934 -1;29082 -1;29358 -1;27778 -1;29122 -1;27956 -1;29398 -1;33315 -1;33395 -1;33419 -1;33954 -1;29660 -1;34940 -1;34952 -1;35208 -1;35676 -1;35699 -1;35887 -1;35926 -1;35681 -1;35903 -1;35722 -1;35956 -1;36159 -1;36203 -1;36212 -1;36245 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07596 B09024.0;24627 B09024.34;24886 B09024.35;24916 B09024.36;25428 B09024.37;27757 B09024.38;27934 B09024.54;29082 B09024.40;29358 B09024.41;27778 B09024.75;29122 B09024.10;27956 B09024.11;29398 B09024.12;33315 B09024.13;33395 B09024.14;33419 B09024.15;33954 B09024.16;29660 B09024.65;34940 B09024.43;34952 B09024.44;35208 B09024.45;35676 B09024.46;35699 B09024.47;35887 B09024.48;35926 B09024.49;35681 B09024.25;35903 B09024.26;35722 B09024.27;35956 B09024.28;36159 B09024.29;36203 B09024.30;36212 B09024.31;36245 B09024.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09040
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09056

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07594 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-165569) 16777216, degreeTerms% "07594 1;07595 -1;24641 -1;24910 -1;24925 -1;25444 -1;27766 -1;27944 -1;29101 -1;29377 -1;27780 -1;29127 -1;27961 -1;29403 -1;33323 -1;33404 -1;33425 -1;33962 -1;29660 -1;34940 -1;34952 -1;35208 -1;35676 -1;35699 -1;35887 -1;35926 -1;35681 -1;35903 -1;35722 -1;35956 -1;36159 -1;36203 -1;36212 -1;36245 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07595 B09024.0;24641 B09024.66;24910 B09024.55;24925 B09024.61;25444 B09024.56;27766 B09024.64;27944 B09024.79;29101 B09024.62;29377 B09024.58;27780 B09024.80;29127 B09024.18;27961 B09024.19;29403 B09024.20;33323 B09024.21;33404 B09024.22;33425 B09024.23;33962 B09024.24;29660 B09024.65;34940 B09024.43;34952 B09024.44;35208 B09024.45;35676 B09024.46;35699 B09024.47;35887 B09024.48;35926 B09024.49;35681 B09024.25;35903 B09024.26;35722 B09024.27;35956 B09024.28;36159 B09024.29;36203 B09024.30;36212 B09024.31;36245 B09024.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07601 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (210157934166656453979726418193691659) 4618791444581972995622963851856707584, degreeTerms% "07601 1;07606 -1;17118 -1;17548 -1;19941 -1;20479 -1;20149 -1;20496 -1;23785 -1;23973 -1;24889 -2;25431 -2;27936 -2;29360 -2;29123 -2;29399 -2;33396 -2;33955 -2;34941 -1;35209 -1;35700 -1;35927 -1;35904 -1;35957 -1;36204 -1;36246 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07606 B09024.0;17118 B09024.50;17548 B09024.51;19941 B09024.78;20479 B09024.53;20149 B09024.2;20496 B09024.4;23785 B09024.6;23973 B09024.8;24889 B09024.35;25431 B09024.37;27936 B09024.54;29360 B09024.41;29123 B09024.10;29399 B09024.12;33396 B09024.14;33955 B09024.16;24889 B09024.55;25431 B09024.56;27936 B09024.79;29360 B09024.58;29123 B09024.18;29399 B09024.20;33396 B09024.22;33955 B09024.24;34941 B09024.43;35209 B09024.45;35700 B09024.47;35927 B09024.49;35904 B09024.26;35957 B09024.28;36204 B09024.30;36246 B09024.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07601 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-69495) 1048576, degreeTerms% "07601 1;07605 -1;17132 -1;17548 -1;20160 -1;20479 -1;19950 -1;20496 -1;23796 -1;23973 -1;24918 -2;25431 -2;29084 -2;29360 -2;27957 -2;29399 -2;33420 -2;33955 -2;34953 -1;35209 -1;35888 -1;35927 -1;35723 -1;35957 -1;36213 -1;36246 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07605 B09024.0;17132 B09024.59;17548 B09024.51;20160 B09024.60;20479 B09024.53;19950 B09024.3;20496 B09024.4;23796 B09024.7;23973 B09024.8;24918 B09024.36;25431 B09024.37;29084 B09024.40;29360 B09024.41;27957 B09024.11;29399 B09024.12;33420 B09024.15;33955 B09024.16;24918 B09024.61;25431 B09024.56;29084 B09024.62;29360 B09024.58;27957 B09024.19;29399 B09024.20;33420 B09024.23;33955 B09024.24;34953 B09024.44;35209 B09024.45;35888 B09024.48;35927 B09024.49;35723 B09024.27;35957 B09024.28;36213 B09024.31;36246 B09024.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07601 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-8850777) 67108864, degreeTerms% "07601 1;07604 -1;18978 -1;19941 -1;20160 -1;20479 -1;23656 -1;23785 -1;23796 -1;23973 -1;27758 -2;27936 -2;29084 -2;29360 -2;33316 -2;33396 -2;33420 -2;33955 -2;35677 -1;35700 -1;35888 -1;35927 -1;36160 -1;36204 -1;36213 -1;36246 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07604 B09024.0;18978 B09024.63;19941 B09024.78;20160 B09024.60;20479 B09024.53;23656 B09024.5;23785 B09024.6;23796 B09024.7;23973 B09024.8;27758 B09024.38;27936 B09024.54;29084 B09024.40;29360 B09024.41;33316 B09024.13;33396 B09024.14;33420 B09024.15;33955 B09024.16;27758 B09024.64;27936 B09024.79;29084 B09024.62;29360 B09024.58;33316 B09024.21;33396 B09024.22;33420 B09024.23;33955 B09024.24;35677 B09024.46;35700 B09024.47;35888 B09024.48;35927 B09024.49;36160 B09024.29;36204 B09024.30;36213 B09024.31;36246 B09024.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07601 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (195329593696166553389429572742836753) 6928187166872959493434445777785061376, degreeTerms% "07601 1;07603 -1;18985 -1;20149 -1;19950 -1;20496 -1;23656 -1;23785 -1;23796 -1;23973 -1;27779 -2;29123 -2;27957 -2;29399 -2;33316 -2;33396 -2;33420 -2;33955 -2;35682 -1;35904 -1;35723 -1;35957 -1;36160 -1;36204 -1;36213 -1;36246 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07603 B09024.0;18985 B09024.1;20149 B09024.2;19950 B09024.3;20496 B09024.4;23656 B09024.5;23785 B09024.6;23796 B09024.7;23973 B09024.8;27779 B09024.75;29123 B09024.10;27957 B09024.11;29399 B09024.12;33316 B09024.13;33396 B09024.14;33420 B09024.15;33955 B09024.16;27779 B09024.80;29123 B09024.18;27957 B09024.19;29399 B09024.20;33316 B09024.21;33396 B09024.22;33420 B09024.23;33955 B09024.24;35682 B09024.70;35904 B09024.26;35723 B09024.27;35957 B09024.28;36160 B09024.29;36204 B09024.30;36213 B09024.31;36246 B09024.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07601 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (231811) 2097152, degreeTerms% "07601 1;07602 -1;24629 -1;24889 -1;24918 -1;25431 -1;27758 -1;27936 -1;29084 -1;29360 -1;27779 -1;29123 -1;27957 -1;29399 -1;33316 -1;33396 -1;33420 -1;33955 -1;29663 -1;34941 -1;34953 -1;35209 -1;35677 -1;35700 -1;35888 -1;35927 -1;35682 -1;35904 -1;35723 -1;35957 -1;36160 -1;36204 -1;36213 -1;36246 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07602 B09024.33;24629 B09024.34;24889 B09024.35;24918 B09024.36;25431 B09024.37;27758 B09024.38;27936 B09024.54;29084 B09024.40;29360 B09024.41;27779 B09024.75;29123 B09024.10;27957 B09024.11;29399 B09024.12;33316 B09024.13;33396 B09024.14;33420 B09024.15;33955 B09024.16;29663 B09024.65;34941 B09024.43;34953 B09024.44;35209 B09024.45;35677 B09024.46;35700 B09024.47;35888 B09024.48;35927 B09024.49;35682 B09024.70;35904 B09024.26;35723 B09024.27;35957 B09024.28;36160 B09024.29;36204 B09024.30;36213 B09024.31;36246 B09024.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (231811) 2097152, degreeTerms% "07601 1;07602 -1;24629 -1;24889 -1;24918 -1;25431 -1;27758 -1;27936 -1;29084 -1;29360 -1;27779 -1;29123 -1;27957 -1;29399 -1;33316 -1;33396 -1;33420 -1;33955 -1;29663 -1;34941 -1;34953 -1;35209 -1;35677 -1;35700 -1;35888 -1;35927 -1;35682 -1;35904 -1;35723 -1;35957 -1;36160 -1;36204 -1;36213 -1;36246 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07607 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3724246355225737952964927704394499) 1539597148193990998540987950618902528, degreeTerms% "07607 1;07611 -1;17121 -1;17549 -1;19945 -1;20482 -2;20151 -1;23787 -1;23974 -1;24890 -1;25433 -1;27941 -1;29363 -2;29087 -1;33398 -1;33956 -1;24913 -1;25445 -1;27950 -1;29381 -2;29105 -1;33407 -1;33963 -1;34943 -1;35210 -1;35705 -1;35933 -2;35891 -1;36206 -1;36247 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07611 B09024.67;17121 B09024.50;17549 B09024.51;19945 B09024.78;20482 B09024.53;20151 B09024.2;20482 B09024.4;23787 B09024.6;23974 B09024.8;24890 B09024.35;25433 B09024.37;27941 B09024.54;29363 B09024.41;29087 B09024.10;29363 B09024.12;33398 B09024.14;33956 B09024.16;24913 B09024.55;25445 B09024.56;27950 B09024.79;29381 B09024.58;29105 B09024.18;29381 B09024.20;33407 B09024.22;33963 B09024.24;34943 B09024.43;35210 B09024.45;35705 B09024.47;35933 B09024.49;35891 B09024.26;35933 B09024.28;36206 B09024.30;36247 B09024.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07607 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-162335) 67108864, degreeTerms% "07607 1;07611 -1;17121 -1;17549 -1;20151 -1;20482 -2;19945 -1;23787 -1;23974 -1;24890 -1;25433 -1;29087 -1;29363 -2;27941 -1;33398 -1;33956 -1;24913 -1;25445 -1;29105 -1;29381 -2;27950 -1;33407 -1;33963 -1;34943 -1;35210 -1;35891 -1;35933 -2;35705 -1;36206 -1;36247 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07611 B09024.67;17121 B09024.50;17549 B09024.51;19945 B09024.78;20482 B09024.53;20151 B09024.2;20482 B09024.4;23787 B09024.6;23974 B09024.8;24890 B09024.35;25433 B09024.37;27941 B09024.54;29363 B09024.41;29087 B09024.10;29363 B09024.12;33398 B09024.14;33956 B09024.16;24913 B09024.55;25445 B09024.56;27950 B09024.79;29381 B09024.58;29105 B09024.18;29381 B09024.20;33407 B09024.22;33963 B09024.24;34943 B09024.43;35210 B09024.45;35705 B09024.47;35933 B09024.49;35891 B09024.26;35933 B09024.28;36206 B09024.30;36247 B09024.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07607 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (2509001) 33554432, degreeTerms% "07607 1;07610 -1;18980 -1;19945 -1;20151 -1;20482 -1;23657 -1;23787 -2;23974 -1;27763 -1;27941 -1;29087 -1;29363 -1;33317 -1;33398 -2;33956 -1;27771 -1;27950 -1;29105 -1;29381 -1;33324 -1;33407 -2;33963 -1;35679 -1;35705 -1;35891 -1;35933 -1;36161 -1;36206 -2;36247 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07610 B09024.67;18980 B09024.63;19945 B09024.78;20151 B09024.60;20482 B09024.53;23657 B09024.5;23787 B09024.6;23787 B09024.7;23974 B09024.8;27763 B09024.38;27941 B09024.54;29087 B09024.40;29363 B09024.41;33317 B09024.13;33398 B09024.14;33398 B09024.15;33956 B09024.16;27771 B09024.64;27950 B09024.79;29105 B09024.62;29381 B09024.58;33324 B09024.21;33407 B09024.22;33407 B09024.23;33963 B09024.24;35679 B09024.46;35705 B09024.47;35891 B09024.48;35933 B09024.49;36161 B09024.29;36206 B09024.30;36206 B09024.31;36247 B09024.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07607 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (2509001) 33554432, degreeTerms% "07607 1;07610 -1;18980 -1;20151 -1;19945 -1;20482 -1;23657 -1;23787 -2;23974 -1;27763 -1;29087 -1;27941 -1;29363 -1;33317 -1;33398 -2;33956 -1;27771 -1;29105 -1;27950 -1;29381 -1;33324 -1;33407 -2;33963 -1;35679 -1;35891 -1;35705 -1;35933 -1;36161 -1;36206 -2;36247 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07610 B09024.67;18980 B09024.63;19945 B09024.78;20151 B09024.60;20482 B09024.53;23657 B09024.5;23787 B09024.6;23787 B09024.7;23974 B09024.8;27763 B09024.38;27941 B09024.54;29087 B09024.40;29363 B09024.41;33317 B09024.13;33398 B09024.14;33398 B09024.15;33956 B09024.16;27771 B09024.64;27950 B09024.79;29105 B09024.62;29381 B09024.58;33324 B09024.21;33407 B09024.22;33407 B09024.23;33963 B09024.24;35679 B09024.46;35705 B09024.47;35891 B09024.48;35933 B09024.49;36161 B09024.29;36206 B09024.30;36206 B09024.31;36247 B09024.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07607 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (4633067699878139073243320020568868733) 27712748667491837973737783111140245504, degreeTerms% "07607 1;07609 -1;24630 -1;24890 -2;25433 -1;27763 -2;27941 -2;29087 -2;29363 -2;33317 -1;33398 -2;33956 -1;29661 -1;34943 -2;35210 -1;35679 -2;35705 -2;35891 -2;35933 -2;36161 -1;36206 -2;36247 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07609 B09024.0;24630 B09024.34;24890 B09024.35;24890 B09024.36;25433 B09024.37;27763 B09024.38;27941 B09024.54;29087 B09024.40;29363 B09024.41;27763 B09024.75;29087 B09024.10;27941 B09024.73;29363 B09024.12;33317 B09024.13;33398 B09024.14;33398 B09024.15;33956 B09024.16;29661 B09024.65;34943 B09024.43;34943 B09024.44;35210 B09024.45;35679 B09024.46;35705 B09024.47;35891 B09024.48;35933 B09024.49;35679 B09024.70;35891 B09024.26;35705 B09024.27;35933 B09024.28;36161 B09024.29;36206 B09024.30;36206 B09024.31;36247 B09024.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07607 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (940925) 33554432, degreeTerms% "07607 1;07608 -1;24642 -1;24913 -2;25445 -1;27771 -2;27950 -2;29105 -2;29381 -2;33324 -1;33407 -2;33963 -1;29661 -1;34943 -2;35210 -1;35679 -2;35705 -2;35891 -2;35933 -2;36161 -1;36206 -2;36247 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07608 B09024.0;24642 B09024.66;24913 B09024.55;24913 B09024.61;25445 B09024.56;27771 B09024.64;27950 B09024.79;29105 B09024.62;29381 B09024.58;27771 B09024.80;29105 B09024.18;27950 B09024.74;29381 B09024.20;33324 B09024.21;33407 B09024.22;33407 B09024.23;33963 B09024.24;29661 B09024.65;34943 B09024.43;34943 B09024.44;35210 B09024.45;35679 B09024.46;35705 B09024.47;35891 B09024.48;35933 B09024.49;35679 B09024.70;35891 B09024.26;35705 B09024.27;35933 B09024.28;36161 B09024.29;36206 B09024.30;36206 B09024.31;36247 B09024.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07612 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-594900542882556153892905910571) 20282409603651670423947251286016, degreeTerms% "07612 1;07615 -1;17122 -1;17550 -1;19946 -1;20483 -2;20152 -1;23788 -1;23975 -1;24892 -1;25435 -2;27942 -1;29364 -2;29104 -1;29380 -2;33399 -1;33957 -2;24911 -1;27949 -1;29088 -1;33406 -1;34944 -1;35211 -1;35706 -1;35934 -2;35892 -1;36207 -1;36248 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07615 B09024.81;17122 B09024.50;17550 B09024.51;19946 B09024.78;20483 B09024.53;20152 B09024.2;20483 B09024.82;23788 B09024.6;23975 B09024.8;24892 B09024.35;25435 B09024.37;27942 B09024.54;29364 B09024.41;29104 B09024.10;29380 B09024.12;33399 B09024.14;33957 B09024.16;24911 B09024.55;25435 B09024.83;27949 B09024.79;29380 B09024.58;29088 B09024.18;29364 B09024.20;33406 B09024.22;33957 B09024.84;34944 B09024.43;35211 B09024.45;35706 B09024.47;35934 B09024.49;35892 B09024.85;35934 B09024.86;36207 B09024.30;36248 B09024.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07612 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1968357) 67108864, degreeTerms% "07612 1;07615 -1;17122 -1;17550 -1;20152 -1;20483 -2;19946 -1;23788 -1;23975 -1;24911 -1;25435 -2;29088 -1;29364 -2;27949 -1;29380 -2;33406 -1;33957 -2;24892 -1;29104 -1;27942 -1;33399 -1;34944 -1;35211 -1;35892 -1;35934 -2;35706 -1;36207 -1;36248 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07615 B09024.81;17122 B09024.50;17550 B09024.51;19946 B09024.78;20483 B09024.53;20152 B09024.2;20483 B09024.82;23788 B09024.6;23975 B09024.8;24892 B09024.35;25435 B09024.37;27942 B09024.54;29364 B09024.41;29104 B09024.10;29380 B09024.12;33399 B09024.14;33957 B09024.16;24911 B09024.55;25435 B09024.83;27949 B09024.79;29380 B09024.58;29088 B09024.18;29364 B09024.20;33406 B09024.22;33957 B09024.84;34944 B09024.43;35211 B09024.45;35706 B09024.47;35934 B09024.49;35892 B09024.85;35934 B09024.86;36207 B09024.30;36248 B09024.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07612 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (989760714086051070390450280239) 20282409603651670423947251286016, degreeTerms% "07612 1;07614 -1;18981 -1;19946 -1;20152 -1;20483 -1;23658 -1;23788 -2;23975 -1;27764 -1;27942 -1;29088 -1;29364 -1;33318 -2;33399 -2;33406 -2;33957 -2;27770 -1;27949 -1;29104 -1;29380 -1;35680 -1;35706 -1;35892 -1;35934 -1;36162 -1;36207 -2;36248 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07614 B09024.81;18981 B09024.63;19946 B09024.78;20152 B09024.87;20483 B09024.53;23658 B09024.5;23788 B09024.6;23788 B09024.88;23975 B09024.8;27764 B09024.38;27942 B09024.54;29088 B09024.40;29364 B09024.41;33318 B09024.13;33399 B09024.14;33406 B09024.15;33957 B09024.16;27770 B09024.64;27949 B09024.79;29104 B09024.62;29380 B09024.58;33318 B09024.89;33406 B09024.22;33399 B09024.23;33957 B09024.84;35680 B09024.46;35706 B09024.47;35892 B09024.48;35934 B09024.49;36162 B09024.29;36207 B09024.30;36207 B09024.90;36248 B09024.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09056
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09072

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07612 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1637421) 33554432, degreeTerms% "07612 1;07614 -1;18981 -1;20152 -1;19946 -1;20483 -1;23658 -1;23788 -2;23975 -1;27770 -1;29104 -1;27949 -1;29380 -1;33318 -2;33399 -2;33406 -2;33957 -2;27764 -1;29088 -1;27942 -1;29364 -1;35680 -1;35892 -1;35706 -1;35934 -1;36162 -1;36207 -2;36248 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07614 B09024.81;18981 B09024.63;19946 B09024.78;20152 B09024.87;20483 B09024.53;23658 B09024.5;23788 B09024.6;23788 B09024.88;23975 B09024.8;27764 B09024.38;27942 B09024.54;29088 B09024.40;29364 B09024.41;33318 B09024.13;33399 B09024.14;33406 B09024.15;33957 B09024.16;27770 B09024.64;27949 B09024.79;29104 B09024.62;29380 B09024.58;33318 B09024.89;33406 B09024.22;33399 B09024.23;33957 B09024.84;35680 B09024.46;35706 B09024.47;35892 B09024.48;35934 B09024.49;36162 B09024.29;36207 B09024.30;36207 B09024.90;36248 B09024.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07612 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (4457267814809115222845591623489) 40564819207303340847894502572032, degreeTerms% "07612 1;07613 -1;24632 -1;24892 -1;24911 -1;25435 -1;27764 -1;27942 -1;29088 -1;29364 -1;27770 -1;29104 -1;27949 -1;29380 -1;33318 -1;33399 -1;33406 -1;33957 -1;29664 -1;34944 -2;35211 -1;35680 -2;35706 -2;35892 -2;35934 -2;36162 -1;36207 -2;36248 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07613 B09024.81;24632 B09024.34;24892 B09024.35;24911 B09024.36;25435 B09024.37;27764 B09024.38;27942 B09024.54;29088 B09024.40;29364 B09024.41;27770 B09024.75;29104 B09024.10;27949 B09024.73;29380 B09024.12;33318 B09024.13;33399 B09024.14;33406 B09024.15;33957 B09024.16;29664 B09024.65;34944 B09024.43;34944 B09024.91;35211 B09024.45;35680 B09024.46;35706 B09024.47;35892 B09024.48;35934 B09024.49;35680 B09024.92;35892 B09024.85;35706 B09024.93;35934 B09024.86;36162 B09024.29;36207 B09024.30;36207 B09024.90;36248 B09024.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07612 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (1843483) 16777216, degreeTerms% "07612 1;07613 -1;24632 -1;24911 -1;24892 -1;25435 -1;27770 -1;27949 -1;29104 -1;29380 -1;27764 -1;29088 -1;27942 -1;29364 -1;33318 -1;33406 -1;33399 -1;33957 -1;29664 -1;34944 -2;35211 -1;35680 -2;35706 -2;35892 -2;35934 -2;36162 -1;36207 -2;36248 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07613 B09024.81;24632 B09024.34;24892 B09024.35;24911 B09024.36;25435 B09024.37;27764 B09024.38;27942 B09024.54;29088 B09024.40;29364 B09024.41;27770 B09024.75;29104 B09024.10;27949 B09024.73;29380 B09024.12;33318 B09024.13;33399 B09024.14;33406 B09024.15;33957 B09024.16;29664 B09024.65;34944 B09024.43;34944 B09024.91;35211 B09024.45;35680 B09024.46;35706 B09024.47;35892 B09024.48;35934 B09024.49;35680 B09024.92;35892 B09024.85;35706 B09024.93;35934 B09024.86;36162 B09024.29;36207 B09024.30;36207 B09024.90;36248 B09024.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07616 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-50903) 8388608, degreeTerms% "07616 1;07622 -1;17123 -1;17551 -1;19944 -1;20485 -1;20153 -1;20498 -1;23789 -1;23978 -1;24894 -1;25436 -1;27940 -1;29366 -1;29125 -1;29401 -1;33403 -1;33961 -1;24915 -1;25446 -1;27948 -1;29383 -1;29129 -1;29405 -1;33411 -1;33967 -1;34947 -1;35214 -1;35707 -1;35935 -1;35907 -1;35958 -1;36208 -1;36249 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07622 B09024.0;17123 B09024.50;17551 B09024.51;19944 B09024.78;20485 B09024.53;20153 B09024.2;20498 B09024.4;23789 B09024.6;23978 B09024.8;24894 B09024.35;25436 B09024.37;27940 B09024.54;29366 B09024.41;29125 B09024.10;29401 B09024.12;33403 B09024.14;33961 B09024.16;24915 B09024.55;25446 B09024.56;27948 B09024.79;29383 B09024.58;29129 B09024.18;29405 B09024.20;33411 B09024.22;33967 B09024.24;34947 B09024.43;35214 B09024.45;35707 B09024.47;35935 B09024.49;35907 B09024.26;35958 B09024.28;36208 B09024.30;36249 B09024.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07616 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-78548609489359630552799983072145) 3833375415090165710126030493057024, degreeTerms% "07616 1;07621 -1;17133 -1;17551 -1;20161 -1;20485 -1;19951 -1;20498 -1;23797 -1;23978 -1;24920 -1;25436 -1;29090 -1;29366 -1;27959 -1;29401 -1;33424 -1;33961 -1;24927 -1;25446 -1;29107 -1;29383 -1;27962 -1;29405 -1;33429 -1;33967 -1;34956 -1;35214 -1;35893 -1;35935 -1;35724 -1;35958 -1;36214 -1;36249 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07621 B09024.0;17133 B09024.59;17551 B09024.51;20161 B09024.60;20485 B09024.53;19951 B09024.3;20498 B09024.4;23797 B09024.7;23978 B09024.8;24920 B09024.36;25436 B09024.37;29090 B09024.40;29366 B09024.41;27959 B09024.11;29401 B09024.12;33424 B09024.15;33961 B09024.16;24927 B09024.61;25446 B09024.56;29107 B09024.62;29383 B09024.58;27962 B09024.19;29405 B09024.20;33429 B09024.23;33967 B09024.24;34956 B09024.44;35214 B09024.45;35893 B09024.48;35935 B09024.49;35724 B09024.27;35958 B09024.28;36214 B09024.31;36249 B09024.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07616 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2196071) 16777216, degreeTerms% "07616 1;07620 -1;18970 -1;19944 -1;20161 -1;20485 -1;23659 -1;23789 -1;23797 -1;23978 -1;27762 -1;27940 -1;29090 -1;29366 -1;33322 -1;33403 -1;33424 -1;33961 -1;27769 -1;27948 -1;29107 -1;29383 -1;33328 -1;33411 -1;33429 -1;33967 -1;35673 -1;35707 -1;35893 -1;35935 -1;36163 -1;36208 -1;36214 -1;36249 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07620 B09024.0;18970 B09024.63;19944 B09024.78;20161 B09024.60;20485 B09024.53;23659 B09024.5;23789 B09024.6;23797 B09024.7;23978 B09024.8;27762 B09024.38;27940 B09024.54;29090 B09024.40;29366 B09024.41;33322 B09024.13;33403 B09024.14;33424 B09024.15;33961 B09024.16;27769 B09024.64;27948 B09024.79;29107 B09024.62;29383 B09024.58;33328 B09024.21;33411 B09024.22;33429 B09024.23;33967 B09024.24;35673 B09024.77;35707 B09024.47;35893 B09024.48;35935 B09024.49;36163 B09024.29;36208 B09024.30;36214 B09024.31;36249 B09024.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07616 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-17954177) 67108864, degreeTerms% "07616 1;07619 -1;18972 -1;20153 -1;19951 -1;20498 -1;23659 -1;23789 -1;23797 -1;23978 -1;27775 -1;29125 -1;27959 -1;29401 -1;33322 -1;33403 -1;33424 -1;33961 -1;27777 -1;29129 -1;27962 -1;29405 -1;33328 -1;33411 -1;33429 -1;33967 -1;35674 -1;35907 -1;35724 -1;35958 -1;36163 -1;36208 -1;36214 -1;36249 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07619 B09024.0;18972 B09024.1;20153 B09024.2;19951 B09024.3;20498 B09024.4;23659 B09024.5;23789 B09024.6;23797 B09024.7;23978 B09024.8;27775 B09024.9;29125 B09024.10;27959 B09024.11;29401 B09024.12;33322 B09024.13;33403 B09024.14;33424 B09024.15;33961 B09024.16;27777 B09024.17;29129 B09024.18;27962 B09024.19;29405 B09024.20;33328 B09024.21;33411 B09024.22;33429 B09024.23;33967 B09024.24;35674 B09024.25;35907 B09024.26;35724 B09024.27;35958 B09024.28;36163 B09024.29;36208 B09024.30;36214 B09024.31;36249 B09024.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07616 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (17335907) 67108864, degreeTerms% "07616 1;07618 -1;24634 -1;24894 -1;24920 -1;25436 -1;27762 -1;27940 -1;29090 -1;29366 -1;27775 -1;29125 -1;27959 -1;29401 -1;33322 -1;33403 -1;33424 -1;33961 -1;29666 -1;34947 -1;34956 -1;35214 -1;35673 -1;35707 -1;35893 -1;35935 -1;35674 -1;35907 -1;35724 -1;35958 -1;36163 -1;36208 -1;36214 -1;36249 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07618 B09024.0;24634 B09024.34;24894 B09024.35;24920 B09024.36;25436 B09024.37;27762 B09024.38;27940 B09024.54;29090 B09024.40;29366 B09024.41;27775 B09024.9;29125 B09024.10;27959 B09024.11;29401 B09024.12;33322 B09024.13;33403 B09024.14;33424 B09024.15;33961 B09024.16;29666 B09024.65;34947 B09024.43;34956 B09024.44;35214 B09024.45;35673 B09024.77;35707 B09024.47;35893 B09024.48;35935 B09024.49;35674 B09024.25;35907 B09024.26;35724 B09024.27;35958 B09024.28;36163 B09024.29;36208 B09024.30;36214 B09024.31;36249 B09024.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07616 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (19508985) 67108864, degreeTerms% "07616 1;07617 -1;24644 -1;24915 -1;24927 -1;25446 -1;27769 -1;27948 -1;29107 -1;29383 -1;27777 -1;29129 -1;27962 -1;29405 -1;33328 -1;33411 -1;33429 -1;33967 -1;29666 -1;34947 -1;34956 -1;35214 -1;35673 -1;35707 -1;35893 -1;35935 -1;35674 -1;35907 -1;35724 -1;35958 -1;36163 -1;36208 -1;36214 -1;36249 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07617 B09024.0;24644 B09024.66;24915 B09024.55;24927 B09024.61;25446 B09024.56;27769 B09024.64;27948 B09024.79;29107 B09024.62;29383 B09024.58;27777 B09024.17;29129 B09024.18;27962 B09024.19;29405 B09024.20;33328 B09024.21;33411 B09024.22;33429 B09024.23;33967 B09024.24;29666 B09024.65;34947 B09024.43;34956 B09024.44;35214 B09024.45;35673 B09024.77;35707 B09024.47;35893 B09024.48;35935 B09024.49;35674 B09024.25;35907 B09024.26;35724 B09024.27;35958 B09024.28;36163 B09024.29;36208 B09024.30;36214 B09024.31;36249 B09024.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07623 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1215463700419238637460550219063866009) 24288266630011289939358529204009304064, degreeTerms% "07623 1;07626 -1;17134 -1;17552 -1;19949 -1;20501 -2;20163 -1;23799 -1;23982 -1;24930 -2;25448 -2;27961 -2;29410 -4;29134 -2;33439 -2;33974 -2;34960 -1;35218 -1;35725 -1;35959 -2;35908 -1;36215 -1;36250 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07626 B09024.67;17134 B09024.50;17552 B09024.51;19949 B09024.78;20501 B09024.53;20163 B09024.2;20501 B09024.4;23799 B09024.6;23982 B09024.8;24930 B09024.35;25448 B09024.37;27961 B09024.54;29410 B09024.41;29134 B09024.10;29410 B09024.12;33439 B09024.14;33974 B09024.16;24930 B09024.55;25448 B09024.56;27961 B09024.79;29410 B09024.58;29134 B09024.18;29410 B09024.20;33439 B09024.22;33974 B09024.24;34960 B09024.43;35218 B09024.45;35725 B09024.47;35959 B09024.49;35908 B09024.26;35959 B09024.28;36215 B09024.30;36250 B09024.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07623 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1679175) 33554432, degreeTerms% "07623 1;07626 -1;17134 -1;17552 -1;20163 -1;20501 -2;19949 -1;23799 -1;23982 -1;24930 -2;25448 -2;29134 -2;29410 -4;27961 -2;33439 -2;33974 -2;34960 -1;35218 -1;35908 -1;35959 -2;35725 -1;36215 -1;36250 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07626 B09024.67;17134 B09024.50;17552 B09024.51;19949 B09024.78;20501 B09024.53;20163 B09024.2;20501 B09024.4;23799 B09024.6;23982 B09024.8;24930 B09024.35;25448 B09024.37;27961 B09024.54;29410 B09024.41;29134 B09024.10;29410 B09024.12;33439 B09024.14;33974 B09024.16;24930 B09024.55;25448 B09024.56;27961 B09024.79;29410 B09024.58;29134 B09024.18;29410 B09024.20;33439 B09024.22;33974 B09024.24;34960 B09024.43;35218 B09024.45;35725 B09024.47;35959 B09024.49;35908 B09024.26;35959 B09024.28;36215 B09024.30;36250 B09024.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07623 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-4758405) 33554432, degreeTerms% "07623 1;07625 -1;18968 -1;19949 -1;20163 -1;20501 -1;23662 -1;23799 -2;23982 -1;27773 -2;27961 -2;29134 -2;29410 -2;33335 -2;33439 -4;33974 -2;35671 -1;35725 -1;35908 -1;35959 -1;36164 -1;36215 -2;36250 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07625 B09024.67;18968 B09024.63;19949 B09024.78;20163 B09024.60;20501 B09024.53;23662 B09024.5;23799 B09024.6;23799 B09024.7;23982 B09024.8;27773 B09024.68;27961 B09024.54;29134 B09024.40;29410 B09024.41;33335 B09024.13;33439 B09024.14;33439 B09024.15;33974 B09024.16;27773 B09024.69;27961 B09024.79;29134 B09024.62;29410 B09024.58;33335 B09024.21;33439 B09024.22;33439 B09024.23;33974 B09024.24;35671 B09024.77;35725 B09024.47;35908 B09024.48;35959 B09024.49;36164 B09024.29;36215 B09024.30;36215 B09024.31;36250 B09024.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07623 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-4758405) 33554432, degreeTerms% "07623 1;07625 -1;18968 -1;20163 -1;19949 -1;20501 -1;23662 -1;23799 -2;23982 -1;27773 -2;29134 -2;27961 -2;29410 -2;33335 -2;33439 -4;33974 -2;35671 -1;35908 -1;35725 -1;35959 -1;36164 -1;36215 -2;36250 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07625 B09024.67;18968 B09024.63;19949 B09024.78;20163 B09024.60;20501 B09024.53;23662 B09024.5;23799 B09024.6;23799 B09024.7;23982 B09024.8;27773 B09024.68;27961 B09024.54;29134 B09024.40;29410 B09024.41;33335 B09024.13;33439 B09024.14;33439 B09024.15;33974 B09024.16;27773 B09024.69;27961 B09024.79;29134 B09024.62;29410 B09024.58;33335 B09024.21;33439 B09024.22;33439 B09024.23;33974 B09024.24;35671 B09024.77;35725 B09024.47;35908 B09024.48;35959 B09024.49;36164 B09024.29;36215 B09024.30;36215 B09024.31;36250 B09024.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07623 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1997106343119550961842535058661) 40564819207303340847894502572032, degreeTerms% "07623 1;07624 -1;24647 -1;24930 -2;25448 -1;27773 -2;27961 -2;29134 -2;29410 -2;33335 -1;33439 -2;33974 -1;29673 -1;34960 -2;35218 -1;35671 -2;35725 -2;35908 -2;35959 -2;36164 -1;36215 -2;36250 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07624 B09024.33;24647 B09024.34;24930 B09024.35;24930 B09024.36;25448 B09024.37;27773 B09024.68;27961 B09024.54;29134 B09024.40;29410 B09024.41;27773 B09024.9;29134 B09024.10;27961 B09024.73;29410 B09024.12;33335 B09024.13;33439 B09024.14;33439 B09024.15;33974 B09024.16;29673 B09024.65;34960 B09024.43;34960 B09024.44;35218 B09024.45;35671 B09024.77;35725 B09024.47;35908 B09024.48;35959 B09024.49;35671 B09024.25;35908 B09024.26;35725 B09024.27;35959 B09024.28;36164 B09024.29;36215 B09024.30;36215 B09024.31;36250 B09024.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (3303935) 67108864, degreeTerms% "07623 1;07624 -1;24647 -1;24930 -2;25448 -1;27773 -2;27961 -2;29134 -2;29410 -2;33335 -1;33439 -2;33974 -1;29673 -1;34960 -2;35218 -1;35671 -2;35725 -2;35908 -2;35959 -2;36164 -1;36215 -2;36250 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07627 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-407651) 67108864, degreeTerms% "07627 1;07630 -1;17135 -1;17553 -1;19952 -1;20502 -2;20166 -1;23803 -1;23983 -1;24931 -2;25451 -2;27965 -2;29413 -4;29137 -2;33440 -2;33975 -2;34961 -1;35219 -1;35726 -1;35960 -2;35909 -1;36319 -1;36370 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07630 B09024.94;17135 B09024.95;17553 B09024.96;19952 B09024.97;20502 B09024.98;20166 B09024.99;20502 B09024.100;23803 B09024.101;23983 B09024.102;24931 B09024.103;25451 B09024.104;27965 B09024.105;29413 B09024.106;29137 B09024.107;29413 B09024.108;33440 B09024.109;33975 B09024.110;24931 B09024.111;25451 B09024.112;27965 B09024.113;29413 B09024.114;29137 B09024.115;29413 B09024.116;33440 B09024.117;33975 B09024.118;34961 B09024.119;35219 B09024.120;35726 B09024.121;35960 B09024.122;35909 B09024.123;35960 B09024.124;36319 B09024.125;36370 B09024.126"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09072
end
