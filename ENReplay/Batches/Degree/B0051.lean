module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import ENReplay.DegreeTransfer.More
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.R000
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayMaskMoves
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import ENReplay.Keys.P009
public import ENReplay.Keys.P029
public import ENReplay.Keys.P031
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P010
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03264

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04453 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-555899599536561643816638615900859657) 6928187166872959493434445777785061376, degreeTerms% "04453 1;04456 -1;16116 -1;16131 -1;17586 -2;17625 -2;20711 -1;20765 -1;17589 -2;17631 -2;20712 -4;20766 -4;21435 -2;21485 -2;20716 -1;20773 -1;21436 -2;21486 -2;21536 -1;21547 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04456 P002.0837;16116 R000.0039;16131 R000.0008;17586 R000.0040;17625 R000.0010;17586 R000.0041;17625 R000.0012;20711 R000.0042;20765 R000.0014;17589 R000.0043;17631 R000.0016;20712 R000.0044;20766 R000.0018;20712 R000.0045;20766 R000.0020;21435 R000.0046;21485 R000.0022;17589 R000.0047;17631 R000.0024;20712 R000.0048;20766 R000.0026;20712 R000.0049;20766 R000.0028;21435 R000.0050;21485 R000.0030;20716 R000.0051;20773 R000.0032;21436 R000.0052;21486 R000.0034;21436 R000.0053;21486 R000.0036;21536 R000.0054;21547 R000.0038"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.DegreeTransfer.More.x4_510_1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04453 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-18958460923526141126419629203748685) 1732046791718239873358611444446265344, degreeTerms% "04453 1;04455 -1;17517 -1;17570 -1;17586 -1;17625 -1;20657 -1;20697 -1;20711 -1;20765 -1;20658 -2;20698 -2;20712 -2;20766 -2;21387 -2;21423 -2;21435 -2;21485 -2;21388 -1;21424 -1;21436 -1;21486 -1;21523 -1;21530 -1;21536 -1;21547 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04455 R000.0068;17517 R000.0055;17570 R000.0009;17586 R000.0040;17625 R000.0010;20657 R000.0056;20697 R000.0013;20711 R000.0042;20765 R000.0014;20658 R000.0057;20698 R000.0017;20712 R000.0044;20766 R000.0018;21387 R000.0058;21423 R000.0021;21435 R000.0046;21485 R000.0022;20658 R000.0059;20698 R000.0025;20712 R000.0048;20766 R000.0026;21387 R000.0060;21423 R000.0029;21435 R000.0050;21485 R000.0030;21388 R000.0061;21424 R000.0033;21436 R000.0052;21486 R000.0034;21523 R000.0062;21530 R000.0037;21536 R000.0054;21547 R000.0038"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.DegreeTransfer.More.x4_510_2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-91819) 8388608, degreeTerms% "04453 1;04455 -1;17517 -1;17570 -1;17586 -1;17625 -1;20657 -1;20697 -1;20711 -1;20765 -1;20658 -2;20698 -2;20712 -2;20766 -2;21387 -2;21423 -2;21435 -2;21485 -2;21388 -1;21424 -1;21436 -1;21486 -1;21523 -1;21530 -1;21536 -1;21547 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04453 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-274017966174042606519759083116508203) 3464093583436479746717222888892530688, degreeTerms% "04453 1;04454 -1;17522 -1;17580 -1;17589 -1;17631 -1;20658 -2;20698 -2;20712 -2;20766 -2;21387 -1;21423 -1;21435 -1;21485 -1;20665 -1;20705 -1;20716 -1;20773 -1;21388 -2;21424 -2;21436 -2;21486 -2;21523 -1;21530 -1;21536 -1;21547 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04454 R000.0069;17522 R000.0070;17580 R000.0015;17589 R000.0043;17631 R000.0016;20658 R000.0057;20698 R000.0017;20712 R000.0044;20766 R000.0018;20658 R000.0065;20698 R000.0019;20712 R000.0045;20766 R000.0020;21387 R000.0058;21423 R000.0021;21435 R000.0046;21485 R000.0022;20665 R000.0071;20705 R000.0031;20716 R000.0051;20773 R000.0032;21388 R000.0061;21424 R000.0033;21436 R000.0052;21486 R000.0034;21388 R000.0067;21424 R000.0035;21436 R000.0053;21486 R000.0036;21523 R000.0062;21530 R000.0037;21536 R000.0054;21547 R000.0038"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.DegreeTransfer.More.x4_510_4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-5308469) 67108864, degreeTerms% "04453 1;04454 -1;17522 -1;17580 -1;17589 -1;17631 -1;20658 -2;20698 -2;20712 -2;20766 -2;21387 -1;21423 -1;21435 -1;21485 -1;20665 -1;20705 -1;20716 -1;20773 -1;21388 -2;21424 -2;21436 -2;21486 -2;21523 -1;21530 -1;21536 -1;21547 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04458 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-230507950761100411543398880161) 20282409603651670423947251286016, degreeTerms% "04458 1;04461 -1;16111 -1;16132 -1;17571 -1;17626 -1;17582 -3;17632 -3;20699 -3;20767 -3;20707 -3;20774 -3;21425 -3;21487 -3;21432 -1;21493 -1;21533 -1;21548 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04461 R000.0072;16111 R000.0007;16132 R000.0008;17571 R000.0009;17626 R000.0010;17582 R000.0011;17632 R000.0012;20699 R000.0013;20767 R000.0014;17582 R000.0015;17632 R000.0016;20699 R000.0017;20767 R000.0018;20707 R000.0019;20774 R000.0020;21425 R000.0021;21487 R000.0022;17582 R000.0023;17632 R000.0024;20699 R000.0025;20767 R000.0026;20707 R000.0027;20774 R000.0028;21425 R000.0029;21487 R000.0030;20707 R000.0031;20774 R000.0032;21425 R000.0033;21487 R000.0034;21432 R000.0035;21493 R000.0036;21533 R000.0037;21548 R000.0038"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.DegreeTransfer.More.x4_510_0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-762687) 67108864, degreeTerms% "04458 1;04461 -1;16111 -1;16132 -1;17571 -1;17626 -1;17582 -3;17632 -3;20699 -3;20767 -3;20707 -3;20774 -3;21425 -3;21487 -3;21432 -1;21493 -1;21533 -1;21548 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04458 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-69799196282976762849171300572591117) 6928187166872959493434445777785061376, degreeTerms% "04458 1;04460 -1;17518 -1;17571 -2;17626 -1;20659 -3;20699 -6;20767 -3;21389 -3;21425 -6;21487 -3;21524 -1;21533 -2;21548 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04460 P002.0837;17518 R000.0055;17571 R000.0009;17571 R000.0040;17626 R000.0010;20659 R000.0056;20699 R000.0013;20699 R000.0042;20767 R000.0014;20659 R000.0057;20699 R000.0017;20699 R000.0044;20767 R000.0018;21389 R000.0058;21425 R000.0021;21425 R000.0046;21487 R000.0022;20659 R000.0059;20699 R000.0025;20699 R000.0048;20767 R000.0026;21389 R000.0060;21425 R000.0029;21425 R000.0050;21487 R000.0030;21389 R000.0061;21425 R000.0033;21425 R000.0052;21487 R000.0034;21524 R000.0062;21533 R000.0037;21533 R000.0054;21548 R000.0038"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.DegreeTransfer.More.x4_510_2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04458 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-9058504521038059972818889712375579) 659827349225996142231851978836672512, degreeTerms% "04458 1;04459 -1;17523 -1;17582 -2;17632 -1;20659 -1;20699 -2;20767 -1;20666 -2;20707 -4;20774 -2;21389 -2;21425 -4;21487 -2;21395 -1;21432 -2;21493 -1;21524 -1;21533 -2;21548 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04459 R000.0063;17523 R000.0064;17582 R000.0011;17582 R000.0041;17632 R000.0012;20659 R000.0056;20699 R000.0013;20699 R000.0042;20767 R000.0014;20666 R000.0065;20707 R000.0019;20707 R000.0045;20774 R000.0020;21389 R000.0058;21425 R000.0021;21425 R000.0046;21487 R000.0022;20666 R000.0066;20707 R000.0027;20707 R000.0049;20774 R000.0028;21389 R000.0060;21425 R000.0029;21425 R000.0050;21487 R000.0030;21395 R000.0067;21432 R000.0035;21432 R000.0053;21493 R000.0036;21524 R000.0062;21533 R000.0037;21533 R000.0054;21548 R000.0038"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.DegreeTransfer.More.x4_510_3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-921309) 67108864, degreeTerms% "04458 1;04459 -1;17523 -1;17582 -2;17632 -1;20659 -1;20699 -2;20767 -1;20666 -2;20707 -4;20774 -2;21389 -2;21425 -4;21487 -2;21395 -1;21432 -2;21493 -1;21524 -1;21533 -2;21548 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def row10 : WeightedRow := ⟨mkRat (-921309) 67108864, degreeTerms% "04458 1;04459 -1;17523 -1;17582 -2;17632 -1;20659 -1;20699 -2;20767 -1;20666 -2;20707 -4;20774 -2;21389 -2;21425 -4;21487 -2;21395 -1;21432 -2;21493 -1;21524 -1;21533 -2;21548 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04462 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (487238171330262858640171784793) 20282409603651670423947251286016, degreeTerms% "04462 1;04465 -1;16112 -1;16133 -1;17572 -1;17628 -2;17581 -1;20700 -1;20768 -1;17583 -2;17633 -2;20701 -2;20769 -4;20706 -2;21426 -2;21488 -2;20708 -1;20775 -1;21427 -1;21489 -2;21431 -1;21534 -1;21549 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04465 R000.0073;16112 R000.0007;16133 R000.0008;17572 R000.0009;17628 R000.0010;17581 R000.0011;17628 R000.0074;20700 R000.0013;20768 R000.0014;17583 R000.0015;17633 R000.0016;20701 R000.0017;20769 R000.0018;20706 R000.0019;20769 R000.0075;21426 R000.0021;21488 R000.0022;17583 R000.0023;17633 R000.0024;20701 R000.0025;20769 R000.0026;20706 R000.0027;20769 R000.0076;21426 R000.0029;21488 R000.0030;20708 R000.0031;20775 R000.0032;21427 R000.0033;21489 R000.0034;21431 R000.0035;21489 R000.0077;21534 R000.0037;21549 R000.0038"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.DegreeTransfer.More.x4_510_0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04462 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1612135) 67108864, degreeTerms% "04462 1;04465 -1;16112 -1;16133 -1;17581 -1;17628 -2;17572 -1;20700 -1;20768 -1;17583 -2;17633 -2;20706 -2;20769 -4;20701 -2;21426 -2;21488 -2;20708 -1;20775 -1;21431 -1;21489 -2;21427 -1;21534 -1;21549 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04465 R000.0073;16112 R000.0007;16133 R000.0008;17572 R000.0009;17628 R000.0010;17581 R000.0011;17628 R000.0074;20700 R000.0013;20768 R000.0014;17583 R000.0015;17633 R000.0016;20701 R000.0017;20769 R000.0018;20706 R000.0019;20769 R000.0075;21426 R000.0021;21488 R000.0022;17583 R000.0023;17633 R000.0024;20701 R000.0025;20769 R000.0026;20706 R000.0027;20769 R000.0076;21426 R000.0029;21488 R000.0030;20708 R000.0031;20775 R000.0032;21427 R000.0033;21489 R000.0034;21431 R000.0035;21489 R000.0077;21534 R000.0037;21549 R000.0038"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.DegreeTransfer.More.x4_510_0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04462 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-67004648451298288956245770877) 2535301200456458802993406410752, degreeTerms% "04462 1;04464 -1;17519 -1;17572 -1;17581 -1;17628 -1;20660 -1;20700 -2;20768 -1;20661 -2;20701 -2;20706 -2;20769 -2;21390 -2;21426 -4;21488 -2;21391 -1;21427 -1;21431 -1;21489 -1;21525 -1;21534 -2;21549 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04464 R000.0073;17519 R000.0055;17572 R000.0009;17581 R000.0040;17628 R000.0010;20660 R000.0056;20700 R000.0013;20700 R000.0078;20768 R000.0014;20661 R000.0057;20701 R000.0017;20706 R000.0044;20769 R000.0018;21390 R000.0058;21426 R000.0021;21426 R000.0079;21488 R000.0022;20661 R000.0059;20701 R000.0025;20706 R000.0048;20769 R000.0026;21390 R000.0060;21426 R000.0029;21426 R000.0080;21488 R000.0030;21391 R000.0061;21427 R000.0033;21431 R000.0052;21489 R000.0034;21525 R000.0062;21534 R000.0037;21534 R000.0081;21549 R000.0038"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.DegreeTransfer.More.x4_510_2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04462 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-443399) 16777216, degreeTerms% "04462 1;04464 -1;17519 -1;17581 -1;17572 -1;17628 -1;20660 -1;20700 -2;20768 -1;20661 -2;20706 -2;20701 -2;20769 -2;21390 -2;21426 -4;21488 -2;21391 -1;21431 -1;21427 -1;21489 -1;21525 -1;21534 -2;21549 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04464 R000.0073;17519 R000.0055;17572 R000.0009;17581 R000.0040;17628 R000.0010;20660 R000.0056;20700 R000.0013;20700 R000.0078;20768 R000.0014;20661 R000.0057;20701 R000.0017;20706 R000.0044;20769 R000.0018;21390 R000.0058;21426 R000.0021;21426 R000.0079;21488 R000.0022;20661 R000.0059;20701 R000.0025;20706 R000.0048;20769 R000.0026;21390 R000.0060;21426 R000.0029;21426 R000.0080;21488 R000.0030;21391 R000.0061;21427 R000.0033;21431 R000.0052;21489 R000.0034;21525 R000.0062;21534 R000.0037;21534 R000.0081;21549 R000.0038"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.DegreeTransfer.More.x4_510_2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04462 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2395699614475736255063126237909) 20282409603651670423947251286016, degreeTerms% "04462 1;04463 -1;17524 -1;17583 -2;17633 -1;20661 -2;20701 -2;20706 -2;20769 -2;21390 -1;21426 -2;21488 -1;20667 -1;20708 -2;20775 -1;21391 -2;21427 -2;21431 -2;21489 -2;21525 -1;21534 -2;21549 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04463 R000.0069;17524 R000.0070;17583 R000.0015;17583 R000.0082;17633 R000.0016;20661 R000.0057;20701 R000.0017;20706 R000.0044;20769 R000.0018;20661 R000.0083;20706 R000.0019;20701 R000.0045;20769 R000.0075;21390 R000.0058;21426 R000.0021;21426 R000.0079;21488 R000.0022;20667 R000.0071;20708 R000.0031;20708 R000.0084;20775 R000.0032;21391 R000.0061;21427 R000.0033;21431 R000.0052;21489 R000.0034;21391 R000.0085;21431 R000.0035;21427 R000.0053;21489 R000.0077;21525 R000.0062;21534 R000.0037;21534 R000.0081;21549 R000.0038"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.DegreeTransfer.More.x4_510_4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03264
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03280

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04462 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-7926707) 67108864, degreeTerms% "04462 1;04463 -1;17524 -1;17583 -2;17633 -1;20661 -2;20701 -2;20706 -2;20769 -2;21390 -1;21426 -2;21488 -1;20667 -1;20708 -2;20775 -1;21391 -2;21427 -2;21431 -2;21489 -2;21525 -1;21534 -2;21549 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04463 R000.0069;17524 R000.0070;17583 R000.0015;17583 R000.0082;17633 R000.0016;20661 R000.0057;20701 R000.0017;20706 R000.0044;20769 R000.0018;20661 R000.0083;20706 R000.0019;20701 R000.0045;20769 R000.0075;21390 R000.0058;21426 R000.0021;21426 R000.0079;21488 R000.0022;20667 R000.0071;20708 R000.0031;20708 R000.0084;20775 R000.0032;21391 R000.0061;21427 R000.0033;21431 R000.0052;21489 R000.0034;21391 R000.0085;21431 R000.0035;21427 R000.0053;21489 R000.0077;21525 R000.0062;21534 R000.0037;21534 R000.0081;21549 R000.0038"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.DegreeTransfer.More.x4_510_4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04466 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-184041) 67108864, degreeTerms% "04466 1;04468 -1;16117 -1;16134 -1;17592 -4;17636 -4;20720 -6;20779 -6;21443 -4;21497 -4;21537 -1;21550 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04468 R000.0086;16117 R000.0087;16134 R000.0088;17592 R000.0089;17636 R000.0090;17592 R000.0091;17636 R000.0092;20720 R000.0093;20779 R000.0094;17592 R000.0095;17636 R000.0096;20720 R000.0097;20779 R000.0098;20720 R000.0099;20779 R000.0100;21443 R000.0101;21497 R000.0102;17592 R000.0103;17636 R000.0104;20720 R000.0105;20779 R000.0106;20720 R000.0107;20779 R000.0108;21443 R000.0109;21497 R000.0110;20720 R000.0111;20779 R000.0112;21443 R000.0113;21497 R000.0114;21443 R000.0115;21497 R000.0116;21537 R000.0117;21550 R000.0118"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.DegreeTransfer.More.x4_511_0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-184041) 67108864, degreeTerms% "04466 1;04468 -1;16117 -1;16134 -1;17592 -4;17636 -4;20720 -6;20779 -6;21443 -4;21497 -4;21537 -1;21550 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04466 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (30051) 67108864, degreeTerms% "04466 1;04467 -1;17527 -1;17592 -2;17636 -1;20671 -3;20720 -6;20779 -3;21399 -3;21443 -6;21497 -3;21526 -1;21537 -2;21550 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04467 R000.0119;17527 R000.0120;17592 R000.0089;17592 R000.0121;17636 R000.0090;20671 R000.0122;20720 R000.0093;20720 R000.0123;20779 R000.0094;20671 R000.0124;20720 R000.0097;20720 R000.0125;20779 R000.0098;21399 R000.0126;21443 R000.0101;21443 R000.0127;21497 R000.0102;20671 R000.0128;20720 R000.0105;20720 R000.0129;20779 R000.0106;21399 R000.0130;21443 R000.0109;21443 R000.0131;21497 R000.0110;21399 R000.0132;21443 R000.0113;21443 R000.0133;21497 R000.0114;21526 R000.0134;21537 R000.0117;21537 R000.0135;21550 R000.0118"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.DegreeTransfer.More.x4_511_2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (30051) 67108864, degreeTerms% "04466 1;04467 -1;17527 -1;17592 -2;17636 -1;20671 -3;20720 -6;20779 -3;21399 -3;21443 -6;21497 -3;21526 -1;21537 -2;21550 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def row5 : WeightedRow := ⟨mkRat (30051) 67108864, degreeTerms% "04466 1;04467 -1;17527 -1;17592 -2;17636 -1;20671 -3;20720 -6;20779 -3;21399 -3;21443 -6;21497 -3;21526 -1;21537 -2;21550 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def row6 : WeightedRow := ⟨mkRat (30051) 67108864, degreeTerms% "04466 1;04467 -1;17527 -1;17592 -2;17636 -1;20671 -3;20720 -6;20779 -3;21399 -3;21443 -6;21497 -3;21526 -1;21537 -2;21550 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04469 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (639501) 67108864, degreeTerms% "04469 1;04473 -1;16118 -1;16135 -1;17593 -1;17637 -1;17595 -3;17638 -3;20722 -3;20781 -3;20723 -3;20782 -3;21445 -3;21499 -3;21446 -1;21500 -1;21539 -1;21552 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04473 P002.0881;16118 R000.0087;16135 R000.0088;17593 R000.0089;17637 R000.0090;17595 R000.0091;17638 R000.0092;20722 R000.0093;20781 R000.0094;17595 R000.0095;17638 R000.0096;20722 R000.0097;20781 R000.0098;20723 R000.0099;20782 R000.0100;21445 R000.0101;21499 R000.0102;17595 R000.0103;17638 R000.0104;20722 R000.0105;20781 R000.0106;20723 R000.0107;20782 R000.0108;21445 R000.0109;21499 R000.0110;20723 R000.0111;20782 R000.0112;21445 R000.0113;21499 R000.0114;21446 R000.0115;21500 R000.0116;21539 R000.0117;21552 R000.0118"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.DegreeTransfer.More.x4_511_0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04469 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-23845) 8388608, degreeTerms% "04469 1;04472 -1;16120 -1;16135 -1;17596 -1;17637 -1;17597 -3;17638 -3;20724 -3;20781 -3;20725 -3;20782 -3;21447 -3;21499 -3;21448 -1;21500 -1;21540 -1;21552 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04472 P002.0881;16120 R000.0136;16135 R000.0088;17596 R000.0121;17637 R000.0090;17597 R000.0137;17638 R000.0092;20724 R000.0123;20781 R000.0094;17597 R000.0138;17638 R000.0096;20724 R000.0125;20781 R000.0098;20725 R000.0139;20782 R000.0100;21447 R000.0127;21499 R000.0102;17597 R000.0140;17638 R000.0104;20724 R000.0129;20781 R000.0106;20725 R000.0141;20782 R000.0108;21447 R000.0131;21499 R000.0110;20725 R000.0142;20782 R000.0112;21447 R000.0133;21499 R000.0114;21448 R000.0143;21500 R000.0116;21540 R000.0135;21552 R000.0118"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.DegreeTransfer.More.x4_511_1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04469 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (125541) 33554432, degreeTerms% "04469 1;04471 -1;17528 -1;17593 -1;17596 -1;17637 -1;20672 -3;20722 -3;20724 -3;20781 -3;21400 -3;21445 -3;21447 -3;21499 -3;21527 -1;21539 -1;21540 -1;21552 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04471 P002.0881;17528 R000.0120;17593 R000.0089;17596 R000.0121;17637 R000.0090;20672 R000.0122;20722 R000.0093;20724 R000.0123;20781 R000.0094;20672 R000.0124;20722 R000.0097;20724 R000.0125;20781 R000.0098;21400 R000.0126;21445 R000.0101;21447 R000.0127;21499 R000.0102;20672 R000.0128;20722 R000.0105;20724 R000.0129;20781 R000.0106;21400 R000.0130;21445 R000.0109;21447 R000.0131;21499 R000.0110;21400 R000.0132;21445 R000.0113;21447 R000.0133;21499 R000.0114;21527 R000.0134;21539 R000.0117;21540 R000.0135;21552 R000.0118"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.DegreeTransfer.More.x4_511_2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04469 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-13549) 67108864, degreeTerms% "04469 1;04470 -1;17529 -1;17595 -1;17597 -1;17638 -1;20672 -1;20722 -1;20724 -1;20781 -1;20673 -2;20723 -2;20725 -2;20782 -2;21400 -2;21445 -2;21447 -2;21499 -2;21401 -1;21446 -1;21448 -1;21500 -1;21527 -1;21539 -1;21540 -1;21552 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04470 R000.0144;17529 R000.0145;17595 R000.0091;17597 R000.0137;17638 R000.0092;20672 R000.0122;20722 R000.0093;20724 R000.0123;20781 R000.0094;20673 R000.0146;20723 R000.0099;20725 R000.0139;20782 R000.0100;21400 R000.0126;21445 R000.0101;21447 R000.0127;21499 R000.0102;20673 R000.0147;20723 R000.0107;20725 R000.0141;20782 R000.0108;21400 R000.0130;21445 R000.0109;21447 R000.0131;21499 R000.0110;21401 R000.0148;21446 R000.0115;21448 R000.0143;21500 R000.0116;21527 R000.0134;21539 R000.0117;21540 R000.0135;21552 R000.0118"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.DegreeTransfer.More.x4_511_3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-13549) 67108864, degreeTerms% "04469 1;04470 -1;17529 -1;17595 -1;17597 -1;17638 -1;20672 -1;20722 -1;20724 -1;20781 -1;20673 -2;20723 -2;20725 -2;20782 -2;21400 -2;21445 -2;21447 -2;21499 -2;21401 -1;21446 -1;21448 -1;21500 -1;21527 -1;21539 -1;21540 -1;21552 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def row12 : WeightedRow := ⟨mkRat (-13549) 67108864, degreeTerms% "04469 1;04470 -1;17529 -1;17595 -1;17597 -1;17638 -1;20672 -1;20722 -1;20724 -1;20781 -1;20673 -2;20723 -2;20725 -2;20782 -2;21400 -2;21445 -2;21447 -2;21499 -2;21401 -1;21446 -1;21448 -1;21500 -1;21527 -1;21539 -1;21540 -1;21552 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04474 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (509169) 67108864, degreeTerms% "04474 1;04478 -1;16121 -1;16136 -1;17599 -1;17640 -1;17610 -3;17647 -3;20733 -3;20791 -3;20741 -3;20799 -3;21456 -3;21509 -3;21464 -1;21517 -1;21542 -1;21554 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04478 P002.0881;16121 R000.0087;16136 R000.0088;17599 R000.0089;17640 R000.0090;17610 R000.0091;17647 R000.0092;20733 R000.0093;20791 R000.0094;17610 R000.0095;17647 R000.0096;20733 R000.0097;20791 R000.0098;20741 R000.0099;20799 R000.0100;21456 R000.0101;21509 R000.0102;17610 R000.0103;17647 R000.0104;20733 R000.0105;20791 R000.0106;20741 R000.0107;20799 R000.0108;21456 R000.0109;21509 R000.0110;20741 R000.0111;20799 R000.0112;21456 R000.0113;21509 R000.0114;21464 R000.0115;21517 R000.0116;21542 R000.0117;21554 R000.0118"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.DegreeTransfer.More.x4_511_0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04474 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-720057) 67108864, degreeTerms% "04474 1;04477 -1;16128 -1;16136 -1;17616 -1;17640 -1;17619 -3;17647 -3;20747 -3;20791 -3;20752 -3;20799 -3;21468 -3;21509 -3;21473 -1;21517 -1;21546 -1;21554 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04477 P002.0881;16128 R000.0136;16136 R000.0088;17616 R000.0121;17640 R000.0090;17619 R000.0137;17647 R000.0092;20747 R000.0123;20791 R000.0094;17619 R000.0138;17647 R000.0096;20747 R000.0125;20791 R000.0098;20752 R000.0139;20799 R000.0100;21468 R000.0127;21509 R000.0102;17619 R000.0140;17647 R000.0104;20747 R000.0129;20791 R000.0106;20752 R000.0141;20799 R000.0108;21468 R000.0131;21509 R000.0110;20752 R000.0142;20799 R000.0112;21468 R000.0133;21509 R000.0114;21473 R000.0143;21517 R000.0116;21546 R000.0135;21554 R000.0118"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.DegreeTransfer.More.x4_511_1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04474 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1081435) 67108864, degreeTerms% "04474 1;04476 -1;17531 -1;17599 -1;17616 -1;17640 -1;20675 -3;20733 -3;20747 -3;20791 -3;21403 -3;21456 -3;21468 -3;21509 -3;21529 -1;21542 -1;21546 -1;21554 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04476 P002.0881;17531 R000.0120;17599 R000.0089;17616 R000.0121;17640 R000.0090;20675 R000.0122;20733 R000.0093;20747 R000.0123;20791 R000.0094;20675 R000.0124;20733 R000.0097;20747 R000.0125;20791 R000.0098;21403 R000.0126;21456 R000.0101;21468 R000.0127;21509 R000.0102;20675 R000.0128;20733 R000.0105;20747 R000.0129;20791 R000.0106;21403 R000.0130;21456 R000.0109;21468 R000.0131;21509 R000.0110;21403 R000.0132;21456 R000.0113;21468 R000.0133;21509 R000.0114;21529 R000.0134;21542 R000.0117;21546 R000.0135;21554 R000.0118"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.DegreeTransfer.More.x4_511_2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03280
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03296

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04474 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-70963) 16777216, degreeTerms% "04474 1;04475 -1;17536 -1;17610 -1;17619 -1;17647 -1;20675 -1;20733 -1;20747 -1;20791 -1;20683 -2;20741 -2;20752 -2;20799 -2;21403 -2;21456 -2;21468 -2;21509 -2;21411 -1;21464 -1;21473 -1;21517 -1;21529 -1;21542 -1;21546 -1;21554 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04475 R000.0144;17536 R000.0145;17610 R000.0091;17619 R000.0137;17647 R000.0092;20675 R000.0122;20733 R000.0093;20747 R000.0123;20791 R000.0094;20683 R000.0146;20741 R000.0099;20752 R000.0139;20799 R000.0100;21403 R000.0126;21456 R000.0101;21468 R000.0127;21509 R000.0102;20683 R000.0147;20741 R000.0107;20752 R000.0141;20799 R000.0108;21403 R000.0130;21456 R000.0109;21468 R000.0131;21509 R000.0110;21411 R000.0148;21464 R000.0115;21473 R000.0143;21517 R000.0116;21529 R000.0134;21542 R000.0117;21546 R000.0135;21554 R000.0118"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.DegreeTransfer.More.x4_511_3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-70963) 16777216, degreeTerms% "04474 1;04475 -1;17536 -1;17610 -1;17619 -1;17647 -1;20675 -1;20733 -1;20747 -1;20791 -1;20683 -2;20741 -2;20752 -2;20799 -2;21403 -2;21456 -2;21468 -2;21509 -2;21411 -1;21464 -1;21473 -1;21517 -1;21529 -1;21542 -1;21546 -1;21554 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def row2 : WeightedRow := ⟨mkRat (-70963) 16777216, degreeTerms% "04474 1;04475 -1;17536 -1;17610 -1;17619 -1;17647 -1;20675 -1;20733 -1;20747 -1;20791 -1;20683 -2;20741 -2;20752 -2;20799 -2;21403 -2;21456 -2;21468 -2;21509 -2;21411 -1;21464 -1;21473 -1;21517 -1;21529 -1;21542 -1;21546 -1;21554 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04479 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-207563) 16777216, degreeTerms% "04479 1;04483 -1;16122 -1;16137 -1;17601 -2;17642 -2;20734 -1;20792 -1;17611 -2;17648 -2;20735 -4;20793 -4;21457 -2;21510 -2;20742 -1;20800 -1;21458 -2;21511 -2;21543 -1;21555 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04483 P002.0881;16122 R000.0087;16137 R000.0088;17601 R000.0089;17642 R000.0090;17601 R000.0091;17642 R000.0092;20734 R000.0093;20792 R000.0094;17611 R000.0095;17648 R000.0096;20735 R000.0097;20793 R000.0098;20735 R000.0099;20793 R000.0100;21457 R000.0101;21510 R000.0102;17611 R000.0103;17648 R000.0104;20735 R000.0105;20793 R000.0106;20735 R000.0107;20793 R000.0108;21457 R000.0109;21510 R000.0110;20742 R000.0111;20800 R000.0112;21458 R000.0113;21511 R000.0114;21458 R000.0115;21511 R000.0116;21543 R000.0117;21555 R000.0118"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.More.x4_511_0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04479 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-684521) 33554432, degreeTerms% "04479 1;04482 -1;16129 -1;16137 -1;17617 -2;17642 -2;20748 -1;20792 -1;17620 -2;17648 -2;20749 -4;20793 -4;21469 -2;21510 -2;20753 -1;20800 -1;21470 -2;21511 -2;21547 -1;21555 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04482 P002.0881;16129 R000.0136;16137 R000.0088;17617 R000.0121;17642 R000.0090;17617 R000.0137;17642 R000.0092;20748 R000.0123;20792 R000.0094;17620 R000.0138;17648 R000.0096;20749 R000.0125;20793 R000.0098;20749 R000.0139;20793 R000.0100;21469 R000.0127;21510 R000.0102;17620 R000.0140;17648 R000.0104;20749 R000.0129;20793 R000.0106;20749 R000.0141;20793 R000.0108;21469 R000.0131;21510 R000.0110;20753 R000.0142;20800 R000.0112;21470 R000.0133;21511 R000.0114;21470 R000.0143;21511 R000.0116;21547 R000.0135;21555 R000.0118"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.More.x4_511_1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04479 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (704981) 67108864, degreeTerms% "04479 1;04481 -1;17532 -1;17601 -1;17617 -1;17642 -1;20676 -1;20734 -1;20748 -1;20792 -1;20677 -2;20735 -2;20749 -2;20793 -2;21404 -2;21457 -2;21469 -2;21510 -2;21405 -1;21458 -1;21470 -1;21511 -1;21530 -1;21543 -1;21547 -1;21555 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04481 R000.0149;17532 R000.0120;17601 R000.0089;17617 R000.0121;17642 R000.0090;20676 R000.0122;20734 R000.0093;20748 R000.0123;20792 R000.0094;20677 R000.0124;20735 R000.0097;20749 R000.0125;20793 R000.0098;21404 R000.0126;21457 R000.0101;21469 R000.0127;21510 R000.0102;20677 R000.0128;20735 R000.0105;20749 R000.0129;20793 R000.0106;21404 R000.0130;21457 R000.0109;21469 R000.0131;21510 R000.0110;21405 R000.0132;21458 R000.0113;21470 R000.0133;21511 R000.0114;21530 R000.0134;21543 R000.0117;21547 R000.0135;21555 R000.0118"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.More.x4_511_2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (704981) 67108864, degreeTerms% "04479 1;04481 -1;17532 -1;17601 -1;17617 -1;17642 -1;20676 -1;20734 -1;20748 -1;20792 -1;20677 -2;20735 -2;20749 -2;20793 -2;21404 -2;21457 -2;21469 -2;21510 -2;21405 -1;21458 -1;21470 -1;21511 -1;21530 -1;21543 -1;21547 -1;21555 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04479 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (118433) 67108864, degreeTerms% "04479 1;04480 -1;17537 -1;17611 -1;17620 -1;17648 -1;20677 -2;20735 -2;20749 -2;20793 -2;21404 -1;21457 -1;21469 -1;21510 -1;20684 -1;20742 -1;20753 -1;20800 -1;21405 -2;21458 -2;21470 -2;21511 -2;21530 -1;21543 -1;21547 -1;21555 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04480 R000.0150;17537 R000.0151;17611 R000.0095;17620 R000.0138;17648 R000.0096;20677 R000.0124;20735 R000.0097;20749 R000.0125;20793 R000.0098;20677 R000.0146;20735 R000.0099;20749 R000.0139;20793 R000.0100;21404 R000.0126;21457 R000.0101;21469 R000.0127;21510 R000.0102;20684 R000.0152;20742 R000.0111;20753 R000.0142;20800 R000.0112;21405 R000.0132;21458 R000.0113;21470 R000.0133;21511 R000.0114;21405 R000.0148;21458 R000.0115;21470 R000.0143;21511 R000.0116;21530 R000.0134;21543 R000.0117;21547 R000.0135;21555 R000.0118"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.More.x4_511_4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (118433) 67108864, degreeTerms% "04479 1;04480 -1;17537 -1;17611 -1;17620 -1;17648 -1;20677 -2;20735 -2;20749 -2;20793 -2;21404 -1;21457 -1;21469 -1;21510 -1;20684 -1;20742 -1;20753 -1;20800 -1;21405 -2;21458 -2;21470 -2;21511 -2;21530 -1;21543 -1;21547 -1;21555 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04484 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-262371) 67108864, degreeTerms% "04484 1;04487 -1;16124 -1;16138 -1;17602 -1;17643 -1;17613 -3;17649 -3;20736 -3;20794 -3;20744 -3;20801 -3;21459 -3;21512 -3;21466 -1;21518 -1;21544 -1;21556 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04487 R000.0086;16124 R000.0087;16138 R000.0088;17602 R000.0089;17643 R000.0090;17613 R000.0091;17649 R000.0092;20736 R000.0093;20794 R000.0094;17613 R000.0095;17649 R000.0096;20736 R000.0097;20794 R000.0098;20744 R000.0099;20801 R000.0100;21459 R000.0101;21512 R000.0102;17613 R000.0103;17649 R000.0104;20736 R000.0105;20794 R000.0106;20744 R000.0107;20801 R000.0108;21459 R000.0109;21512 R000.0110;20744 R000.0111;20801 R000.0112;21459 R000.0113;21512 R000.0114;21466 R000.0115;21518 R000.0116;21544 R000.0117;21556 R000.0118"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.More.x4_511_0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-262371) 67108864, degreeTerms% "04484 1;04487 -1;16124 -1;16138 -1;17602 -1;17643 -1;17613 -3;17649 -3;20736 -3;20794 -3;20744 -3;20801 -3;21459 -3;21512 -3;21466 -1;21518 -1;21544 -1;21556 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04484 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-234551) 67108864, degreeTerms% "04484 1;04486 -1;17533 -1;17602 -2;17643 -1;20678 -3;20736 -6;20794 -3;21406 -3;21459 -6;21512 -3;21531 -1;21544 -2;21556 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04486 P002.0881;17533 R000.0120;17602 R000.0089;17602 R000.0121;17643 R000.0090;20678 R000.0122;20736 R000.0093;20736 R000.0123;20794 R000.0094;20678 R000.0124;20736 R000.0097;20736 R000.0125;20794 R000.0098;21406 R000.0126;21459 R000.0101;21459 R000.0127;21512 R000.0102;20678 R000.0128;20736 R000.0105;20736 R000.0129;20794 R000.0106;21406 R000.0130;21459 R000.0109;21459 R000.0131;21512 R000.0110;21406 R000.0132;21459 R000.0113;21459 R000.0133;21512 R000.0114;21531 R000.0134;21544 R000.0117;21544 R000.0135;21556 R000.0118"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.DegreeTransfer.More.x4_511_2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04484 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-166131) 16777216, degreeTerms% "04484 1;04485 -1;17538 -1;17613 -2;17649 -1;20678 -1;20736 -2;20794 -1;20685 -2;20744 -4;20801 -2;21406 -2;21459 -4;21512 -2;21412 -1;21466 -2;21518 -1;21531 -1;21544 -2;21556 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04485 R000.0144;17538 R000.0145;17613 R000.0091;17613 R000.0137;17649 R000.0092;20678 R000.0122;20736 R000.0093;20736 R000.0123;20794 R000.0094;20685 R000.0146;20744 R000.0099;20744 R000.0139;20801 R000.0100;21406 R000.0126;21459 R000.0101;21459 R000.0127;21512 R000.0102;20685 R000.0147;20744 R000.0107;20744 R000.0141;20801 R000.0108;21406 R000.0130;21459 R000.0109;21459 R000.0131;21512 R000.0110;21412 R000.0148;21466 R000.0115;21466 R000.0143;21518 R000.0116;21531 R000.0134;21544 R000.0117;21544 R000.0135;21556 R000.0118"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.DegreeTransfer.More.x4_511_3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-166131) 16777216, degreeTerms% "04484 1;04485 -1;17538 -1;17613 -2;17649 -1;20678 -1;20736 -2;20794 -1;20685 -2;20744 -4;20801 -2;21406 -2;21459 -4;21512 -2;21412 -1;21466 -2;21518 -1;21531 -1;21544 -2;21556 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def row14 : WeightedRow := ⟨mkRat (-166131) 16777216, degreeTerms% "04484 1;04485 -1;17538 -1;17613 -2;17649 -1;20678 -1;20736 -2;20794 -1;20685 -2;20744 -4;20801 -2;21406 -2;21459 -4;21512 -2;21412 -1;21466 -2;21518 -1;21531 -1;21544 -2;21556 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04488 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (124915) 8388608, degreeTerms% "04488 1;04491 -1;16125 -1;16139 -1;17603 -1;17645 -2;17612 -1;20737 -1;20795 -1;17614 -2;17650 -2;20738 -2;20796 -4;20743 -2;21460 -2;21513 -2;20745 -1;20802 -1;21461 -1;21514 -2;21465 -1;21545 -1;21557 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04491 R000.0153;16125 R000.0087;16139 R000.0088;17603 R000.0089;17645 R000.0090;17612 R000.0091;17645 R000.0154;20737 R000.0093;20795 R000.0094;17614 R000.0095;17650 R000.0096;20738 R000.0097;20796 R000.0098;20743 R000.0099;20796 R000.0155;21460 R000.0101;21513 R000.0102;17614 R000.0103;17650 R000.0104;20738 R000.0105;20796 R000.0106;20743 R000.0107;20796 R000.0156;21460 R000.0109;21513 R000.0110;20745 R000.0111;20802 R000.0112;21461 R000.0113;21514 R000.0114;21465 R000.0115;21514 R000.0157;21545 R000.0117;21557 R000.0118"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.DegreeTransfer.More.x4_511_0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03296
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03312

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04488 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (124915) 8388608, degreeTerms% "04488 1;04491 -1;16125 -1;16139 -1;17612 -1;17645 -2;17603 -1;20737 -1;20795 -1;17614 -2;17650 -2;20743 -2;20796 -4;20738 -2;21460 -2;21513 -2;20745 -1;20802 -1;21465 -1;21514 -2;21461 -1;21545 -1;21557 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04491 R000.0153;16125 R000.0087;16139 R000.0088;17603 R000.0089;17645 R000.0090;17612 R000.0091;17645 R000.0154;20737 R000.0093;20795 R000.0094;17614 R000.0095;17650 R000.0096;20738 R000.0097;20796 R000.0098;20743 R000.0099;20796 R000.0155;21460 R000.0101;21513 R000.0102;17614 R000.0103;17650 R000.0104;20738 R000.0105;20796 R000.0106;20743 R000.0107;20796 R000.0156;21460 R000.0109;21513 R000.0110;20745 R000.0111;20802 R000.0112;21461 R000.0113;21514 R000.0114;21465 R000.0115;21514 R000.0157;21545 R000.0117;21557 R000.0118"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.DegreeTransfer.More.x4_511_0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04488 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-28855) 4194304, degreeTerms% "04488 1;04490 -1;17534 -1;17603 -1;17612 -1;17645 -1;20679 -1;20737 -2;20795 -1;20680 -2;20738 -2;20743 -2;20796 -2;21407 -2;21460 -4;21513 -2;21408 -1;21461 -1;21465 -1;21514 -1;21532 -1;21545 -2;21557 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04490 R000.0153;17534 R000.0120;17603 R000.0089;17612 R000.0121;17645 R000.0090;20679 R000.0122;20737 R000.0093;20737 R000.0158;20795 R000.0094;20680 R000.0124;20738 R000.0097;20743 R000.0125;20796 R000.0098;21407 R000.0126;21460 R000.0101;21460 R000.0159;21513 R000.0102;20680 R000.0128;20738 R000.0105;20743 R000.0129;20796 R000.0106;21407 R000.0130;21460 R000.0109;21460 R000.0160;21513 R000.0110;21408 R000.0132;21461 R000.0113;21465 R000.0133;21514 R000.0114;21532 R000.0134;21545 R000.0117;21545 R000.0161;21557 R000.0118"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.DegreeTransfer.More.x4_511_2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04488 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-28855) 4194304, degreeTerms% "04488 1;04490 -1;17534 -1;17612 -1;17603 -1;17645 -1;20679 -1;20737 -2;20795 -1;20680 -2;20743 -2;20738 -2;20796 -2;21407 -2;21460 -4;21513 -2;21408 -1;21465 -1;21461 -1;21514 -1;21532 -1;21545 -2;21557 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04490 R000.0153;17534 R000.0120;17603 R000.0089;17612 R000.0121;17645 R000.0090;20679 R000.0122;20737 R000.0093;20737 R000.0158;20795 R000.0094;20680 R000.0124;20738 R000.0097;20743 R000.0125;20796 R000.0098;21407 R000.0126;21460 R000.0101;21460 R000.0159;21513 R000.0102;20680 R000.0128;20738 R000.0105;20743 R000.0129;20796 R000.0106;21407 R000.0130;21460 R000.0109;21460 R000.0160;21513 R000.0110;21408 R000.0132;21461 R000.0113;21465 R000.0133;21514 R000.0114;21532 R000.0134;21545 R000.0117;21545 R000.0161;21557 R000.0118"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.DegreeTransfer.More.x4_511_2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04488 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-111139) 2097152, degreeTerms% "04488 1;04489 -1;17539 -1;17614 -2;17650 -1;20680 -2;20738 -2;20743 -2;20796 -2;21407 -1;21460 -2;21513 -1;20686 -1;20745 -2;20802 -1;21408 -2;21461 -2;21465 -2;21514 -2;21532 -1;21545 -2;21557 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04489 R000.0150;17539 R000.0151;17614 R000.0095;17614 R000.0162;17650 R000.0096;20680 R000.0124;20738 R000.0097;20743 R000.0125;20796 R000.0098;20680 R000.0163;20743 R000.0099;20738 R000.0139;20796 R000.0155;21407 R000.0126;21460 R000.0101;21460 R000.0159;21513 R000.0102;20686 R000.0152;20745 R000.0111;20745 R000.0164;20802 R000.0112;21408 R000.0132;21461 R000.0113;21465 R000.0133;21514 R000.0114;21408 R000.0165;21465 R000.0115;21461 R000.0143;21514 R000.0157;21532 R000.0134;21545 R000.0117;21545 R000.0161;21557 R000.0118"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.DegreeTransfer.More.x4_511_4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-111139) 2097152, degreeTerms% "04488 1;04489 -1;17539 -1;17614 -2;17650 -1;20680 -2;20738 -2;20743 -2;20796 -2;21407 -1;21460 -2;21513 -1;20686 -1;20745 -2;20802 -1;21408 -2;21461 -2;21465 -2;21514 -2;21532 -1;21545 -2;21557 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00400 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2501361) 33554432, degreeTerms% "00400 1;00401 -1;01847 -1;02430 -1;02625 -2;02929 -2;03220 -1;03466 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00401 P001.0481;01847 P001.0537;02430 P001.0577;02625 P001.0573;02929 P001.0528;02625 P001.0536;02929 P001.0570;03220 P001.0534;03466 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00400 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-362779) 67108864, degreeTerms% "00400 1;00413 -1;00946 -1;02430 -1;01622 -2;02929 -2;02363 -1;03466 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00413 P001.0481;00946 P001.0523;01622 P001.0524;01622 P001.0525;02363 P001.0526;02430 P001.0577;02929 P001.0528;02929 P001.0570;03466 P001.0530"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00400 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1290585) 67108864, degreeTerms% "00400 1;00404 -1;01240 -1;02625 -1;01622 -1;02929 -1;02151 -1;03220 -1;02363 -1;03466 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00404 P001.0571;01240 P001.0572;01622 P001.0524;02151 P001.0532;02363 P001.0526;02625 P001.0573;02929 P001.0528;03220 P001.0534;03466 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (1290585) 67108864, degreeTerms% "00400 1;00404 -1;01240 -1;02625 -1;01622 -1;02929 -1;02151 -1;03220 -1;02363 -1;03466 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01843 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1639277) 67108864, degreeTerms% "01843 1;01847 -1;04496 -1;06074 -1;06213 -2;08662 -2;09093 -1;12024 -1;12321 -1;12376 -1;12547 -2;12674 -2;12964 -1;13323 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01847 P002.0921;04496 P002.0922;06074 P002.0923;06213 P002.0924;08662 P002.0925;06213 P002.0926;08662 P002.0927;09093 P002.0928;12024 P002.0929;12321 P002.0955;12376 P002.0931;12547 P002.0932;12674 P002.0933;12547 P002.0934;12674 P002.0935;12964 P002.0936;13323 P002.0937"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01843 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-911541) 33554432, degreeTerms% "01843 1;01846 -1;04755 -1;06074 -1;07132 -2;08662 -2;11947 -1;12024 -1;07248 -1;12376 -1;09906 -2;12674 -2;13106 -1;13323 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01846 P002.0921;04755 P002.0938;06074 P002.0923;07132 P002.0939;08662 P002.0925;07132 P002.0940;08662 P002.0927;11947 P002.0941;12024 P002.0929;07248 P002.0942;12376 P002.0931;09906 P002.0943;12674 P002.0933;09906 P002.0944;12674 P002.0935;13106 P002.0945;13323 P002.0937"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01843 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-166877) 8388608, degreeTerms% "01843 1;01845 -1;05176 -1;06213 -1;07132 -1;08662 -1;08543 -1;09093 -1;11947 -1;12024 -1;09536 -1;12547 -1;09906 -1;12674 -1;12797 -1;12964 -1;13106 -1;13323 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01845 P002.0946;05176 P002.0947;06213 P002.0924;07132 P002.0939;08662 P002.0925;08543 P002.0948;09093 P002.0928;11947 P002.0941;12024 P002.0929;09536 P002.0949;12547 P002.0932;09906 P002.0943;12674 P002.0933;12797 P002.0950;12964 P002.0936;13106 P002.0945;13323 P002.0937"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-166877) 8388608, degreeTerms% "01843 1;01845 -1;05176 -1;06213 -1;07132 -1;08662 -1;08543 -1;09093 -1;11947 -1;12024 -1;09536 -1;12547 -1;09906 -1;12674 -1;12797 -1;12964 -1;13106 -1;13323 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01843 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2488825) 67108864, degreeTerms% "01843 1;01844 -1;06053 -1;12321 -1;07248 -1;12376 -1;09536 -2;12547 -2;09906 -2;12674 -2;12797 -1;12964 -1;13106 -1;13323 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01844 P002.0921;06053 P002.0951;12321 P002.0955;07248 P002.0942;12376 P002.0931;09536 P002.0949;12547 P002.0932;09906 P002.0943;12674 P002.0933;09536 P002.0952;12547 P002.0934;09906 P002.0944;12674 P002.0935;12797 P002.0950;12964 P002.0936;13106 P002.0945;13323 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04492 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-71849) 33554432, degreeTerms% "04492 1;04496 -1;16140 -1;16527 -1;16550 -2;17786 -2;17851 -1;21572 -1;21692 -2;22116 -2;22190 -4;22764 -4;22924 -2;23289 -2;23507 -1;23632 -1;23671 -2;23760 -2;23825 -1;23901 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04496 P002.0922;16140 R000.0166;16527 R000.0167;16550 R000.0168;17786 R000.0169;16550 R000.0170;17786 R000.0171;17851 R000.0172;21572 R000.0173;21692 R000.0174;22116 R000.0175;22190 R000.0176;22764 R000.0177;22190 R000.0178;22764 R000.0179;22924 R000.0180;23289 R000.0181;21692 R000.0182;22116 R000.0183;22190 R000.0184;22764 R000.0185;22190 R000.0186;22764 R000.0187;22924 R000.0188;23289 R000.0189;23507 R000.0190;23632 R000.0191;23671 R000.0192;23760 R000.0193;23671 R000.0194;23760 R000.0195;23825 R000.0196;23901 R000.0197"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.DegreeTransfer.More.x4_633_0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04492 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-38045) 524288, degreeTerms% "04492 1;04495 -1;16398 -1;16527 -1;17732 -2;17786 -2;21558 -1;21572 -1;22079 -2;22116 -2;22709 -4;22764 -4;23241 -2;23289 -2;23611 -1;23632 -1;23712 -2;23760 -2;23859 -1;23901 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04495 P002.0922;16398 R000.0198;16527 R000.0167;17732 R000.0199;17786 R000.0169;17732 R000.0200;17786 R000.0171;21558 R000.0201;21572 R000.0173;22079 R000.0202;22116 R000.0175;22709 R000.0203;22764 R000.0177;22709 R000.0204;22764 R000.0179;23241 R000.0205;23289 R000.0181;22079 R000.0206;22116 R000.0183;22709 R000.0207;22764 R000.0185;22709 R000.0208;22764 R000.0187;23241 R000.0209;23289 R000.0189;23611 R000.0210;23632 R000.0191;23712 R000.0211;23760 R000.0193;23712 R000.0212;23760 R000.0195;23859 R000.0213;23901 R000.0197"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.DegreeTransfer.More.x4_633_1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03312
end
