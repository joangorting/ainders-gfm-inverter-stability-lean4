/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import GFMGrid.PolyCircle

/-!
# Pillar 3 Exact Rational Putinar SOS Certificate (3D Coupled 2-Bus Unequal-Damping GFM Network)

Bornholm Energy Island HVDC-GFM Hub (`M₁=1/50, D₁=3/10`) coupled via AC sea cable (`P₁₂=4/3`)
to Offshore Wind GFM Cluster (`M₂=1/100, D₂=1/20`), `D₁/M₁ = 15 ≠ 5 = D₂/M₂`.
Verifies all 4 `CholeskyNat` Gram matrices (`4×4`, `4×4`, `13×13`, `3×3`) and all 3 polynomial
identities in pure GMP-`Nat` arithmetic.
-/

@[expose] public section

namespace GFMGrid

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def p3_DV : Nat := 10000
def p3_c_num : Nat := 97
def p3_c_den : Nat := 100
def p3_DcV : Nat := 10000
def p3_V_int : Poly := [
    ((0, 0, 0, 2), SNat.p 2971),
    ((0, 0, 1, 1), SNat.m 2695),
    ((0, 0, 2, 0), SNat.p 1283),
    ((0, 1, 0, 0), SNat.p 7424),
    ((0, 1, 0, 1), SNat.m 428),
    ((0, 1, 1, 0), SNat.m 7),
    ((1, 0, 0, 1), SNat.m 2914),
    ((1, 0, 1, 0), SNat.p 1991),
    ((1, 1, 0, 0), SNat.p 802),
    ((2, 0, 0, 0), SNat.p 835)
  ]

def p3_zv : List Mono := [(0, 0, 0, 1), (0, 0, 1, 0), (0, 1, 0, 0), (1, 0, 0, 0)]
def p3_zs : List Mono := [(0, 0, 0, 1), (0, 0, 1, 0), (0, 1, 0, 0), (1, 0, 0, 0)]
def p3_zq : List Mono := [(0, 0, 0, 1), (0, 0, 1, 0), (0, 1, 0, 0), (1, 0, 0, 0), (0, 0, 0, 2), (0, 0, 1, 1), (0, 0, 2, 0), (0, 1, 0, 1), (0, 1, 1, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 1, 0, 0), (2, 0, 0, 0)]
def p3_zpi : List Mono := [(0, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]

def p3_QV_n : Nat := 4
def p3_QV_D : Nat := 20000
def p3_QV_S2 : Nat := 1152921504606846976
def p3_QV_DEN : Nat := 1
def p3_QV_W : List (List SNat) := [
    [SNat.p 5922, SNat.m 2695, SNat.m 428, SNat.m 2914],
    [SNat.m 2695, SNat.p 2546, SNat.m 7, SNat.p 1991],
    [SNat.m 428, SNat.m 7, SNat.p 7404, SNat.p 802],
    [SNat.m 2914, SNat.p 1991, SNat.p 802, SNat.p 9074]
  ]
def p3_QV_R : List (List SNat) := [
    [SNat.p 81184323464, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 38272456089, SNat.p 35126207904, SNat.p 0, SNat.p 0],
    [SNat.m 6078148871, SNat.m 6852323397, SNat.p 90640089456, SNat.p 0],
    [SNat.m 41382536936, SNat.p 20259954899, SNat.p 8957863948, SNat.p 89563829176]
  ]
theorem p3_QV_meta : checkMatMeta p3_QV_n p3_QV_W p3_QV_R = true := by rfl
theorem p3_QV_rows : checkRowsRange p3_QV_S2 p3_QV_DEN 0 p3_QV_n p3_QV_W p3_QV_R = true := by rfl
def p3_Qs_n : Nat := 4
def p3_Qs_D : Nat := 100000
def p3_Qs_S2 : Nat := 1152921504606846976
def p3_Qs_DEN : Nat := 1
def p3_Qs_W : List (List SNat) := [
    [SNat.p 3194, SNat.m 19389, SNat.p 917, SNat.p 7423],
    [SNat.m 19389, SNat.p 149511, SNat.m 1974, SNat.m 74455],
    [SNat.p 917, SNat.m 1974, SNat.p 264925, SNat.m 3272],
    [SNat.p 7423, SNat.m 74455, SNat.m 3272, SNat.p 84946]
  ]
def p3_Qs_R : List (List SNat) := [
    [SNat.p 59609199319, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 375009148052, SNat.p 177801606602, SNat.p 0, SNat.p 0],
    [SNat.p 17736004372, SNat.p 24607746369, SNat.p 551714099814, SNat.p 0],
    [SNat.p 143570731136, SNat.m 179978312168, SNat.m 3425451010, SNat.p 211637459075]
  ]
theorem p3_Qs_meta : checkMatMeta p3_Qs_n p3_Qs_W p3_Qs_R = true := by rfl
theorem p3_Qs_rows : checkRowsRange p3_Qs_S2 p3_Qs_DEN 0 p3_Qs_n p3_Qs_W p3_Qs_R = true := by rfl
def p3_Q0_n : Nat := 13
def p3_Q0_D : Nat := 11220000000000
def p3_Q0_S2 : Nat := 1152921504606846976
def p3_Q0_DEN : Nat := 1
def p3_Q0_W : List (List SNat) := [
    [SNat.p 286314204000, SNat.m 610667574000, SNat.p 1219062143280, SNat.m 1584672782000, SNat.p 0, SNat.m 75847200000, SNat.p 200277000000, SNat.p 194529230940, SNat.m 683100105600, SNat.m 1925688600000, SNat.p 651994200000, SNat.p 280170275616, SNat.p 172828069680],
    [SNat.m 610667574000, SNat.p 4569269826000, SNat.m 3475617151920, SNat.m 2355487530000, SNat.p 75847200000, SNat.m 200277000000, SNat.p 0, SNat.m 6796204905600, SNat.p 6487520761920, SNat.p 873364800000, SNat.p 1656633000000, SNat.p 2392227679182, SNat.m 1554565783020],
    [SNat.p 1219062143280, SNat.m 3475617151920, SNat.p 14793895065840, SNat.m 11242317889000, SNat.p 373937030940, SNat.m 2921602305600, SNat.p 3565047361920, SNat.p 11377507016880, SNat.m 5050980320820, SNat.m 9499518324384, SNat.p 1978995079182, SNat.p 923047053500, SNat.p 880412712564],
    [SNat.m 1584672782000, SNat.m 2355487530000, SNat.m 11242317889000, SNat.p 31306002860000, SNat.m 475391400000, SNat.p 836451000000, SNat.m 1617363000000, SNat.p 678480275616, SNat.m 3665899120818, SNat.p 21673938469680, SNat.m 12305120983020, SNat.m 10148398487436, SNat.m 1703602631500],
    [SNat.p 0, SNat.p 75847200000, SNat.p 373937030940, SNat.m 475391400000, SNat.p 106470776280, SNat.m 694614873480, SNat.p 215656446984, SNat.p 22898797020, SNat.p 427152378840, SNat.p 195228841500, SNat.m 72265871370, SNat.p 275622105000, SNat.m 152850770160],
    [SNat.m 75847200000, SNat.m 200277000000, SNat.m 2921602305600, SNat.p 836451000000, SNat.m 694614873480, SNat.p 5771123223492, SNat.m 2539559029590, SNat.m 427699421160, SNat.m 2195996295900, SNat.m 1964518871370, SNat.p 679813673880, SNat.m 566045918240, SNat.p 1154873750250],
    [SNat.p 200277000000, SNat.p 0, SNat.p 3565047361920, SNat.m 1617363000000, SNat.p 215656446984, SNat.m 2539559029590, SNat.p 2152249717860, SNat.p 1911421304100, SNat.m 34287540210, SNat.m 1198863126120, SNat.p 598165526310, SNat.m 174825069540, SNat.m 224955058680],
    [SNat.p 194529230940, SNat.m 6796204905600, SNat.p 11377507016880, SNat.p 678480275616, SNat.p 22898797020, SNat.m 427699421160, SNat.p 1911421304100, SNat.p 26643340216020, SNat.m 14227348761450, SNat.m 435950295000, SNat.m 1249680518240, SNat.m 5347791586764, SNat.p 6041179298550],
    [SNat.m 683100105600, SNat.p 6487520761920, SNat.m 5050980320820, SNat.m 3665899120818, SNat.p 427152378840, SNat.m 2195996295900, SNat.m 34287540210, SNat.m 14227348761450, SNat.p 11982176191260, SNat.p 2182180881760, SNat.p 762157130460, SNat.p 4811926009737, SNat.m 4253198081055],
    [SNat.m 1925688600000, SNat.p 873364800000, SNat.m 9499518324384, SNat.p 21673938469680, SNat.p 195228841500, SNat.m 1964518871370, SNat.m 1198863126120, SNat.m 435950295000, SNat.p 2182180881760, SNat.p 20502849814920, SNat.m 10252051449750, SNat.m 5426670501450, SNat.m 2359998062004],
    [SNat.p 651994200000, SNat.p 1656633000000, SNat.p 1978995079182, SNat.m 12305120983020, SNat.m 72265871370, SNat.p 679813673880, SNat.p 598165526310, SNat.m 1249680518240, SNat.p 762157130460, SNat.m 10252051449750, SNat.p 7915151970660, SNat.p 3498699918945, SNat.p 2121608148627],
    [SNat.p 280170275616, SNat.p 2392227679182, SNat.p 923047053500, SNat.m 10148398487436, SNat.p 275622105000, SNat.m 566045918240, SNat.m 174825069540, SNat.m 5347791586764, SNat.p 4811926009737, SNat.m 5426670501450, SNat.p 3498699918945, SNat.p 4731711489252, SNat.m 840419502780],
    [SNat.p 172828069680, SNat.m 1554565783020, SNat.p 880412712564, SNat.m 1703602631500, SNat.m 152850770160, SNat.p 1154873750250, SNat.m 224955058680, SNat.p 6041179298550, SNat.m 4253198081055, SNat.m 2359998062004, SNat.p 2121608148627, SNat.m 840419502780, SNat.p 3104428023312]
  ]
def p3_Q0_R : List (List SNat) := [
    [SNat.p 574228545190389, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 1226082862176871, SNat.p 1940198669484194, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.p 2447602043144038, SNat.m 518581346088882, SNat.p 3285750751873203, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 3181665807866105, SNat.m 3410309599443280, SNat.m 2112936065713724, SNat.p 3142498503584351, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.p 0, SNat.p 45070574121909, SNat.p 138322361511321, SNat.m 32495815077191, SNat.p 316500642159850, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 152284083883749, SNat.m 215244228428081, SNat.m 945680049263520, SNat.m 716743589823208, SNat.m 2159925202497045, SNat.p 714467045957939, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.p 402111079485935, SNat.p 254108772984685, SNat.p 991489672936688, SNat.p 756160858292151, SNat.p 393708513959898, SNat.m 674622102558763, SNat.p 299664183910299, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.p 390570854590653, SNat.m 3791683124933378, SNat.p 3102826452129694, SNat.m 1384197638879115, SNat.m 874807267338020, SNat.m 1675537069879908, SNat.p 649013907761500, SNat.p 806503329800861, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 1371511061478713, SNat.p 2988362007163586, SNat.m 279011352930837, SNat.p 321884866010054, SNat.p 1285429910957458, SNat.p 903950607862709, SNat.m 368477648116158, SNat.m 430119641100312, SNat.p 176370355299622, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 3866348715527790, SNat.m 1924309555894136, SNat.m 756851986513436, SNat.p 1440016288662935, SNat.p 1463811637503320, SNat.p 294191759083998, SNat.m 182969310438961, SNat.m 68227894157933, SNat.p 253209864695251, SNat.p 90466721133625, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.p 1309057413385305, SNat.p 1811660180157286, SNat.p 5194417007193, SNat.m 1219589382997386, SNat.m 648717472644228, SNat.m 1255945993796556, SNat.p 93654410319162, SNat.p 595457124474845, SNat.m 487408262906931, SNat.m 131703230671169, SNat.p 159789810154856, SNat.p 0, SNat.p 0],
    [SNat.p 562518771340802, SNat.p 1777006352321123, SNat.p 185315654132184, SNat.m 1100671379073643, SNat.p 556963934668322, SNat.p 566712080540612, SNat.m 226007679055800, SNat.m 201519409723049, SNat.p 95004562933675, SNat.p 21555215462258, SNat.m 12045126267250, SNat.p 47304318226304, SNat.p 0],
    [SNat.p 346999813580667, SNat.m 704485483088849, SNat.m 60748288181280, SNat.m 1079062891442220, SNat.m 540711560835777, SNat.m 1072227879844246, SNat.p 486673069657533, SNat.p 331943242009112, SNat.m 32068487019077, SNat.m 3019226305189, SNat.m 26905963454741, SNat.m 4622090338079, SNat.p 56260936320089]
  ]
theorem p3_Q0_meta : checkMatMeta p3_Q0_n p3_Q0_W p3_Q0_R = true := by rfl
theorem p3_Q0_rows : checkRowsRange p3_Q0_S2 p3_Q0_DEN 0 p3_Q0_n p3_Q0_W p3_Q0_R = true := by rfl
def p3_Qpi_n : Nat := 3
def p3_Qpi_D : Nat := 20000
def p3_Qpi_S2 : Nat := 1152921504606846976
def p3_Qpi_DEN : Nat := 1
def p3_Qpi_W : List (List SNat) := [
    [SNat.p 10296, SNat.m 14, SNat.m 856],
    [SNat.m 14, SNat.p 2566, SNat.m 2695],
    [SNat.m 856, SNat.m 2695, SNat.p 5942]
  ]
def p3_Qpi_R : List (List SNat) := [
    [SNat.p 107830514533, SNat.p 0, SNat.p 0],
    [SNat.m 149687694, SNat.p 52108677084, SNat.p 0],
    [SNat.m 9152333291, SNat.m 59654046515, SNat.p 54453917794]
  ]
theorem p3_Qpi_meta : checkMatMeta p3_Qpi_n p3_Qpi_W p3_Qpi_R = true := by rfl
theorem p3_Qpi_rows : checkRowsRange p3_Qpi_S2 p3_Qpi_DEN 0 p3_Qpi_n p3_Qpi_W p3_Qpi_R = true := by rfl

def p3_rho_poly : Poly :=
  [((0, 1, 0, 0), SNat.p 2), ((0, 0, 2, 0), SNat.p 1), ((0, 0, 0, 2), SNat.p 1)]

def p3_du3 : Poly :=
  [((0, 0, 1, 0), SNat.p 30), ((0, 1, 1, 0), SNat.m 30),
   ((0, 0, 0, 1), SNat.m 30), ((0, 1, 0, 1), SNat.p 30)]
def p3_dv3 : Poly := [((1, 0, 1, 0), SNat.p 30), ((1, 0, 0, 1), SNat.m 30)]
def p3_dW1_3 : Poly := [((0, 0, 1, 0), SNat.m 45), ((0, 1, 0, 0), SNat.p 12), ((1, 0, 0, 0), SNat.m 16)]
def p3_dW2_3 : Poly := [((0, 0, 0, 1), SNat.m 15), ((0, 1, 0, 0), SNat.m 24), ((1, 0, 0, 0), SNat.p 32)]

def p3_Vdot_int3 : Poly :=
  polyAdd
    (polyAdd (polyMul (polyPartialU p3_V_int) p3_du3)
             (polyMul (polyPartialV p3_V_int) p3_dv3))
    (polyAdd (polyMul (polyPartialW1 p3_V_int) p3_dW1_3)
             (polyMul (polyPartialW2 p3_V_int) p3_dW2_3))

def p3_Ds : Nat := 100000
def p3_csv_scaled : Nat := 114528

def p3_s_int : Poly :=
  polyAdd [((0, 1, 0, 0), SNat.p p3_csv_scaled)]
          (polyScale (SNat.p 1) (gramToPoly p3_Qs_W p3_zs))

def p3_cV_int : Poly :=
  polyAdd [((0, 0, 0, 0), SNat.p 9700)]
          (polyScale (SNat.m 1) p3_V_int)

theorem p3_V_orderGe2 : polyOrderGe2 p3_V_int = true := by rfl

theorem p3_id_QV :
    checkPolyEq
      (polyAdd (polyScale (SNat.p 2) p3_V_int)
               (polyScale (SNat.m 20) p3_rho_poly))
      (polyScale (SNat.p 1) (gramToPoly p3_QV_W p3_zv)) = true := by rfl

theorem p3_id_Q0 :
    checkPolyEq
      (polyAdd
        (polyAdd (polyScale (SNat.m 374000000) p3_Vdot_int3)
                 (polyScale (SNat.m 5610000000) p3_rho_poly))
        (polyScale (SNat.m 11220) (polyMul p3_s_int p3_cV_int)))
      (polyScale (SNat.p 1) (gramToPoly p3_Q0_W p3_zq)) = true := by rfl

def p3_Vpi_diff_int : Poly := [
    ((0, 0, 0, 0), SNat.p 5148),
    ((0, 0, 0, 1), SNat.m 856),
    ((0, 0, 0, 2), SNat.p 2971),
    ((0, 0, 1, 0), SNat.m 14),
    ((0, 0, 1, 1), SNat.m 2695),
    ((0, 0, 2, 0), SNat.p 1283)
  ]

theorem p3_id_Qpi :
    checkPolyEq
      (polyScale (SNat.p 2) p3_Vpi_diff_int)
      (polyScale (SNat.p 1) (gramToPoly p3_Qpi_W p3_zpi)) = true := by rfl

end GFMGrid
