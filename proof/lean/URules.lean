-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import ULift
/- ## Fast evaluation using sums of packed vectors -/
namespace U9.Eval
open Local
/- After removing a common factor of 9313920 the four weights for two exterior
triples meeting in 0, 1, 2, 3 points are 2907, 171, 19, 3. For intersection
size j this is 323 - 152j, plus 2584 for complementary triples and 136 for
equal triples. Thus one needs just the total, the six sums over triples
containing a given vertex, the diagonal and complementary pairs. For exterior
pairs the weights after division by 11491200 are 153, 9, 1. The two polynomial
identities and the bound for the weighted digit are proved below. -/
def poly3 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 : ℕ) :=
  (Nat.sub (Nat.add (Nat.add (Nat.mul 323 (Nat.mul (Nat.add (Nat.add (Nat.add (Nat.add u0 u1) (Nat.add u2 (Nat.add u3 u4))) (Nat.add (Nat.add u5 u6) (Nat.add u7 (Nat.add u8 u9)))) (Nat.add (Nat.add (Nat.add u10 u11) (Nat.add u12 (Nat.add u13 u14))) (Nat.add (Nat.add u15 u16) (Nat.add u17 (Nat.add u18 u19))))) (Nat.add (Nat.add (Nat.add (Nat.add u0 u1) (Nat.add u2 (Nat.add u3 u4))) (Nat.add (Nat.add u5 u6) (Nat.add u7 (Nat.add u8 u9)))) (Nat.add (Nat.add (Nat.add u10 u11) (Nat.add u12 (Nat.add u13 u14))) (Nat.add (Nat.add u15 u16) (Nat.add u17 (Nat.add u18 u19))))))) (Nat.mul 5168 (Nat.add (Nat.add (Nat.add (Nat.mul u0 u19) (Nat.mul u1 u18)) (Nat.add (Nat.mul u2 u17) (Nat.add (Nat.mul u3 u16) (Nat.mul u4 u15)))) (Nat.add (Nat.add (Nat.mul u5 u14) (Nat.mul u6 u13)) (Nat.add (Nat.mul u7 u12) (Nat.add (Nat.mul u8 u11) (Nat.mul u9 u10))))))) (Nat.mul 136 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul u0 u0) (Nat.mul u1 u1)) (Nat.add (Nat.mul u2 u2) (Nat.add (Nat.mul u3 u3) (Nat.mul u4 u4)))) (Nat.add (Nat.add (Nat.mul u5 u5) (Nat.mul u6 u6)) (Nat.add (Nat.mul u7 u7) (Nat.add (Nat.mul u8 u8) (Nat.mul u9 u9))))) (Nat.add (Nat.add (Nat.add (Nat.mul u10 u10) (Nat.mul u11 u11)) (Nat.add (Nat.mul u12 u12) (Nat.add (Nat.mul u13 u13) (Nat.mul u14 u14)))) (Nat.add (Nat.add (Nat.mul u15 u15) (Nat.mul u16 u16)) (Nat.add (Nat.mul u17 u17) (Nat.add (Nat.mul u18 u18) (Nat.mul u19 u19)))))))) (Nat.mul 152 (Nat.add (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.add u0 u1) (Nat.add u2 (Nat.add u3 u4))) (Nat.add (Nat.add u5 u6) (Nat.add u7 (Nat.add u8 u9)))) (Nat.add (Nat.add (Nat.add u0 u1) (Nat.add u2 (Nat.add u3 u4))) (Nat.add (Nat.add u5 u6) (Nat.add u7 (Nat.add u8 u9))))) (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.add u0 u1) (Nat.add u2 (Nat.add u3 u10))) (Nat.add (Nat.add u11 u12) (Nat.add u13 (Nat.add u14 u15)))) (Nat.add (Nat.add (Nat.add u0 u1) (Nat.add u2 (Nat.add u3 u10))) (Nat.add (Nat.add u11 u12) (Nat.add u13 (Nat.add u14 u15))))) (Nat.mul (Nat.add (Nat.add (Nat.add u0 u4) (Nat.add u5 (Nat.add u6 u10))) (Nat.add (Nat.add u11 u12) (Nat.add u16 (Nat.add u17 u18)))) (Nat.add (Nat.add (Nat.add u0 u4) (Nat.add u5 (Nat.add u6 u10))) (Nat.add (Nat.add u11 u12) (Nat.add u16 (Nat.add u17 u18))))))) (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.add u1 u4) (Nat.add u7 (Nat.add u8 u10))) (Nat.add (Nat.add u13 u14) (Nat.add u16 (Nat.add u17 u19)))) (Nat.add (Nat.add (Nat.add u1 u4) (Nat.add u7 (Nat.add u8 u10))) (Nat.add (Nat.add u13 u14) (Nat.add u16 (Nat.add u17 u19))))) (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.add u2 u5) (Nat.add u7 (Nat.add u9 u11))) (Nat.add (Nat.add u13 u15) (Nat.add u16 (Nat.add u18 u19)))) (Nat.add (Nat.add (Nat.add u2 u5) (Nat.add u7 (Nat.add u9 u11))) (Nat.add (Nat.add u13 u15) (Nat.add u16 (Nat.add u18 u19))))) (Nat.mul (Nat.add (Nat.add (Nat.add u3 u6) (Nat.add u8 (Nat.add u9 u12))) (Nat.add (Nat.add u14 u15) (Nat.add u17 (Nat.add u18 u19)))) (Nat.add (Nat.add (Nat.add u3 u6) (Nat.add u8 (Nat.add u9 u12))) (Nat.add (Nat.add u14 u15) (Nat.add u17 (Nat.add u18 u19))))))))))

def u3 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 : ℕ) :=
  Nat.mul 9313920 (Nat.land (Nat.shiftRight (poly3 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19) 2640) 0xffffffffffffffffffff)
def poly5 (u0 u1 u2 u3 u4 u5 : ℕ) :=
  (Nat.sub (Nat.add (Nat.mul 9 (Nat.mul (Nat.add (Nat.add u0 (Nat.add u1 u2)) (Nat.add u3 (Nat.add u4 u5))) (Nat.add (Nat.add u0 (Nat.add u1 u2)) (Nat.add u3 (Nat.add u4 u5))))) (Nat.mul 288 (Nat.add (Nat.mul u0 u5) (Nat.add (Nat.mul u1 u4) (Nat.mul u2 u3))))) (Nat.mul 8 (Nat.add (Nat.add (Nat.mul u0 u0) (Nat.add (Nat.mul u1 u1) (Nat.mul u2 u2))) (Nat.add (Nat.mul u3 u3) (Nat.add (Nat.mul u4 u4) (Nat.mul u5 u5))))))

def u5 (u0 u1 u2 u3 u4 u5 : ℕ) :=
  Nat.mul 11491200 (Nat.land (Nat.shiftRight (poly5 u0 u1 u2 u3 u4 u5) 2640) 0xffffffffffffffffffff)
end U9.Eval

/- ## Evaluating a matrix presentation -/
namespace U9.Eval
open Local
def ae (g i j : ℕ) := Nat.land (Nat.shiftRight g (Nat.add (Nat.mul 9 i) j)) 1
def al3 (g a b c x : ℕ) :=
  Nat.add (ae g a x) (Nat.add (Nat.mul 2 (ae g b x)) (Nat.mul 4 (ae g c x)))
def al5 (g a b c d e x : ℕ) :=
  Nat.add (al3 g a b c x) (Nat.add (Nat.mul 8 (ae g d x)) (Nat.mul 16 (ae g e x)))
def ae3 (g a b c : ℕ) :=
  Nat.add (ae g a b) (Nat.add (Nat.mul 2 (ae g a c)) (Nat.mul 4 (ae g b c)))
def ae5 (g a b c d e : ℕ) :=
  Nat.add (ae3 g a b c)
    (Nat.add (Nat.mul 8 (al3 g a b c d))
      (Nat.add (Nat.mul 64 (al3 g a b c e)) (Nat.mul 512 (ae g d e))))
def tags3 : ℕ := 0xf2fff1f0
def fastSet3 (g t d e f x h i ld le lf lx lh li : ℕ) :=
  u3
    (vec (f3 t ld le lf (ae3 g d e f)))
    (vec (f3 t ld le lx (ae3 g d e x)))
    (vec (f3 t ld le lh (ae3 g d e h)))
    (vec (f3 t ld le li (ae3 g d e i)))
    (vec (f3 t ld lf lx (ae3 g d f x)))
    (vec (f3 t ld lf lh (ae3 g d f h)))
    (vec (f3 t ld lf li (ae3 g d f i)))
    (vec (f3 t ld lx lh (ae3 g d x h)))
    (vec (f3 t ld lx li (ae3 g d x i)))
    (vec (f3 t ld lh li (ae3 g d h i)))
    (vec (f3 t le lf lx (ae3 g e f x)))
    (vec (f3 t le lf lh (ae3 g e f h)))
    (vec (f3 t le lf li (ae3 g e f i)))
    (vec (f3 t le lx lh (ae3 g e x h)))
    (vec (f3 t le lx li (ae3 g e x i)))
    (vec (f3 t le lh li (ae3 g e h i)))
    (vec (f3 t lf lx lh (ae3 g f x h)))
    (vec (f3 t lf lx li (ae3 g f x i)))
    (vec (f3 t lf lh li (ae3 g f h i)))
    (vec (f3 t lx lh li (ae3 g x h i)))

def fastR3 (g a b c d e f x h i : ℕ) :=
  fastSet3 g (permAt tags3 (ae3 g a b c)) d e f x h i
    (al3 g a b c d) (al3 g a b c e) (al3 g a b c f) (al3 g a b c x) (al3 g a b c h) (al3 g a b c i)

def fastG3 (g p : ℕ) :=
  fastR3 g (permAt p 0) (permAt p 1) (permAt p 2) (permAt p 3) (permAt p 4) (permAt p 5) (permAt p 6) (permAt p 7) (permAt p 8)
def tags5 : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcfffffffffffffffffffffffffffffffbfffffffffffffff8fffffff3fffffffffffffffffffffffffffffffffffffdfffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffafffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9fffffffffffffff6fffffff2fffffffffffffffffffffffffffffffffffffffffffffffffffffff5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0
def fastSet5 (g t f x h i lf lx lh li : ℕ) :=
  u5
    (vec (f5 t lf lx (ae g f x)))
    (vec (f5 t lf lh (ae g f h)))
    (vec (f5 t lf li (ae g f i)))
    (vec (f5 t lx lh (ae g x h)))
    (vec (f5 t lx li (ae g x i)))
    (vec (f5 t lh li (ae g h i)))

def fastR5 (g a b c d e f x h i : ℕ) :=
  fastSet5 g (permAt tags5 (ae5 g a b c d e)) f x h i
    (al5 g a b c d e f) (al5 g a b c d e x) (al5 g a b c d e h) (al5 g a b c d e i)

def fastG5 (g p : ℕ) :=
  fastR5 g (permAt p 0) (permAt p 1) (permAt p 2) (permAt p 3) (permAt p 4) (permAt p 5) (permAt p 6) (permAt p 7) (permAt p 8)
end U9.Eval

/- ## Computing presentations and the combined inequality -/
namespace U9.Eval
open Local
def base3 : ℕ := 0x543210876643210875653210874654210873654310872654320871654321870743210865753210864754210863754310862754320861754321860763210854764210853764310852764320851764321850765210843765310842765320841765321840765410832765420831765421830765430821765431820765432810843210765853210764854210763854310762854320761854321760863210754864210753864310752864320751864321750865210743865310742865320741865321740865410732865420731865421730865430721865431720865432710873210654874210653874310652874320651874321650875210643875310642875320641875321640875410632875420631875421630875430621875431620875432610876210543876310542876320541876321540876410532876420531876421530876430521876431520876432510876510432876520431876521430876530421876531420876532410876540321876541320876542310876543210
def subs3 : ℕ := 0xe06832188c260b0360a85228942a0cc2512491486311489446190a84c1a0b037034190c46130560a85228942984a249228c452250c85419c0d06431184b05429144984a249188a431c0d06431160a852261288c381a0c8582a13070341607
def ord3 : ℕ := 0x210120201021210120210
def head3 (g p : ℕ) := ae3 g (permAt p 0) (permAt p 1) (permAt p 2)
def order3 (g b : ℕ) :=
  let q := rawField ord3 12 4095 (head3 g b)
  (Nat.add (Nat.add (Nat.shiftLeft (permAt b (permAt q 0)) 0) (Nat.shiftLeft (permAt b (permAt q 1)) 4)) (Nat.add (Nat.shiftLeft (permAt b (permAt q 2)) 8) (Nat.land b 0xffffff000)))
def pres3 (g i : ℕ) := order3 g (rawField base3 36 68719476735 i)
def base5 : ℕ := 0x321087654421087653431087652432087651432187650521087643531087642532087641532187640541087632542087631542187630543087621543187620543287610621087543631087542632087541632187540641087532642087531642187530643087521643187520643287510651087432652087431652187430653087421653187420653287410654087321654187320654287310654387210721086543731086542732086541732186540741086532742086531742186530743086521743186520743286510751086432752086431752186430753086421753186420753286410754086321754186320754286310754386210761085432762085431762185430763085421763185420763285410764085321764185320764285310764385210765084321765184320765284310765384210765483210821076543831076542832076541832176540841076532842076531842176530843076521843176520843276510851076432852076431852176430853076421853176420853276410854076321854176320854276310854376210861075432862075431862175430863075421863175420863275410864075321864175320864275310864375210865074321865174320865274310865374210865473210871065432872065431872165430873065421873165420873265410874065321874165320874265310874365210875064321875164320875264310875364210875463210876054321876154320876254310876354210876453210876543210
def subs5 : ℕ := 0x3e1e8f278bc3d8ea74ba3cce57278dc5e1ee369b2d8eb355a9d3697479ccd6672d95c9e3b1b8bc3de2e972b8db2d569b3596c75cad566ad55a9d3a9b4ba3cf275399b4d6672e96cae4f1e8ec6e2f0f7c3d1e4f1763a9d2e672b8db8da6cb59aad36733596c75e2e972b65aacd5cad55a9d3c9d4da5d1e7c3d1e4ec75399b8da6b33978ba5b2b93c7c3d1d8dc5e1f
def ord5 : ℕ := 0x43210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004032140132402314021300000000000000000000403214031240321403210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004132041032000000000041230412030000000000000000000000000000000000000000000000000041320413020000000000413204132000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032410000003204100000321400000032104000002304114032320413214032104412033201400000231402314023104041323214040213321040000023104413022301440312231044132041032000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004231000000420310000042130000004210300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000423100000042301000004231000000423100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003142031042000000000031240312040000024031130424203142130421033120442013000000000000000000000000000000000000000000000000000000000000000000000000000000000000042310132401320404231401233124031204000004230113204420314032142310132044203100000000000000000000000000000000000000000000000000000000000030421301423024130214000000000000000000000000000000000000000000000241302413024103031424213030214421030000000000000000000000000000000000000000000003241014230142030324130124412304120300000000000000000000000000000000000000000000042310413204230103214421304123042130000000000000000000000000000000000003421000000000000000000000304213041230421304210000000000314203140200000000003142031420000002410331402240133041224103314203104200000324100000032401000003241000000324100000032401142033204130421324101420332041000003241031420324010421332140312403214000000241031420342031042134213041230421030000000000000000000000000000000000043210000000000000000000000000000000000004302100000000000000000000000000000000000431200000000000000000000000000000000000043102000000000000000000000000000000000004321000000000000000000000000000000000000432010000000000000000000000000000000000043210000000000000000000000000000000000004321000000000000000000000000000000000000340210000000000000000000021430210431204343021000000000000000000000000000000431204310200000000000000000000213402130421304430120000000000000000000000000432100000043201000000000000000000001234012304123044302100000000000000000000043214013240231432100000000000000000000021340213041230443021000000000000000000000000000000000003412000000000000000000000000000000034120341020000000000204312014300000000000214343120000000000020341203140000000000203144310200000000000000023410000000000000000432100000000000143201430200000000004123043201000000000002341201340000000000023144312000000000004132041302000000000041320431200000000000000000000000000000000000034102000000000000000000002143021403214033401200000000002043120413000000000020413341020000024310204312043121430214302143021043000002341000000234010000023410000003410200000234011430223041214302340114302430210000023410204312341004312231400431243120000002341014302230412134023140413204310200000000000000000000000000000000000342100000000000000000000000000342100000034201000000000000000243100000000000000003421000000243100000024301000002431000000431020000010432000001024300000012430000043210000001034200000103240000010324000004320100000013420000010234000000132400000432100000042310000004230100000423100000043210000000000000000000000000000000000003420100000000000000000000124301240312403340210000000000134201340200000000003124034201000002430113402240312134024301134023402100000104320000010423000001042300000342010000010432143201043212430124301243012043000001043213420134200432104321132404321000000243011342013042123404231013240432010000000000000000000000000000000000034210000000000000000000000342130142302413421000000000000243120143000000000002413341200000024310203412431003412241300341234120000000143200000102430000001423000003421000000103421432014320034210342114230342100000001432024310243104321014320243102143000002431014320243100342103142032414321000000000000000000000000000000000000342100000000000000000000021430214031240334021000000000031420314020000000000314203412000000243101340224031214302413031420341020000032410000003240100000324100000034210000002340114320140321243032410142303420100000234101342023410043210413204231342100000024310143202430104321243101432043210
def head5 (g p : ℕ) := ae5 g (permAt p 0) (permAt p 1) (permAt p 2) (permAt p 3) (permAt p 4)
def order5 (g b : ℕ) :=
  let q := rawField ord5 20 1048575 (head5 g b)
  (Nat.add (Nat.add (Nat.shiftLeft (permAt b (permAt q 0)) 0) (Nat.add (Nat.shiftLeft (permAt b (permAt q 1)) 4) (Nat.shiftLeft (permAt b (permAt q 2)) 8))) (Nat.add (Nat.shiftLeft (permAt b (permAt q 3)) 12) (Nat.add (Nat.shiftLeft (permAt b (permAt q 4)) 16) (Nat.land b 0xffff00000))))
def pres5 (g i : ℕ) := order5 g (rawField base5 36 68719476735 i)

def subsetAt (k i : ℕ) := rawField (if k = 3 then subs3 else subs5) 9 511 i

def occupied (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => Nat.lor (occupied w k) (Nat.shiftLeft 1 (permAt w k))

def occ3 (w : ℕ) := (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 (permAt w 0))) (Nat.shiftLeft 1 (permAt w 1))) (Nat.shiftLeft 1 (permAt w 2)))

def occ5 (w : ℕ) := (Nat.lor (Nat.lor (occ3 w) (Nat.shiftLeft 1 (permAt w 3))) (Nat.shiftLeft 1 (permAt w 4)))

def occ9 (w : ℕ) := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (occ5 w) (Nat.shiftLeft 1 (permAt w 5))) (Nat.shiftLeft 1 (permAt w 6))) (Nat.shiftLeft 1 (permAt w 7))) (Nat.shiftLeft 1 (permAt w 8)))

def permOK (k g i p : ℕ) :=
  (occ9 p == 511) && ((if k = 3 then occ3 p else occ5 p) == subsetAt k i) &&
    (if k = 3 then decide (permAt tags3 (head3 g p) < 15)
     else decide (permAt tags5 (head5 g p) < 15))

def matOK (m g : ℕ) :=
  eachBelow 9 fun i => eachBelow 9 fun j =>
    ae g i j == (edgeBit m i j).toNat
def inflate (m : ℕ) :=
  (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 0x202 (rawField m 1 1 0)) (Nat.mul 0x40004 (rawField m 1 1 1))) (Nat.add (Nat.mul 0x80800 (rawField m 1 1 2)) (Nat.mul 0x8000008 (rawField m 1 1 3)))) (Nat.add (Nat.add (Nat.mul 0x10001000 (rawField m 1 1 4)) (Nat.mul 0x20200000 (rawField m 1 1 5))) (Nat.add (Nat.mul 0x1000000010 (rawField m 1 1 6)) (Nat.add (Nat.mul 0x2000002000 (rawField m 1 1 7)) (Nat.mul 0x4000400000 (rawField m 1 1 8)))))) (Nat.add (Nat.add (Nat.add (Nat.mul 0x8080000000 (rawField m 1 1 9)) (Nat.mul 0x200000000020 (rawField m 1 1 10))) (Nat.add (Nat.mul 0x400000004000 (rawField m 1 1 11)) (Nat.mul 0x800000800000 (rawField m 1 1 12)))) (Nat.add (Nat.add (Nat.mul 0x1000100000000 (rawField m 1 1 13)) (Nat.mul 0x2020000000000 (rawField m 1 1 14))) (Nat.add (Nat.mul 0x40000000000040 (rawField m 1 1 15)) (Nat.add (Nat.mul 0x80000000008000 (rawField m 1 1 16)) (Nat.mul 0x100000001000000 (rawField m 1 1 17))))))) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 0x200000200000000 (rawField m 1 1 18)) (Nat.mul 0x400040000000000 (rawField m 1 1 19))) (Nat.add (Nat.mul 0x808000000000000 (rawField m 1 1 20)) (Nat.mul 0x8000000000000080 (rawField m 1 1 21)))) (Nat.add (Nat.add (Nat.mul 0x10000000000010000 (rawField m 1 1 22)) (Nat.mul 0x20000000002000000 (rawField m 1 1 23))) (Nat.add (Nat.mul 0x40000000400000000 (rawField m 1 1 24)) (Nat.add (Nat.mul 0x80000080000000000 (rawField m 1 1 25)) (Nat.mul 0x100010000000000000 (rawField m 1 1 26)))))) (Nat.add (Nat.add (Nat.add (Nat.mul 0x202000000000000000 (rawField m 1 1 27)) (Nat.mul 0x1000000000000000100 (rawField m 1 1 28))) (Nat.add (Nat.mul 0x2000000000000020000 (rawField m 1 1 29)) (Nat.mul 0x4000000000004000000 (rawField m 1 1 30)))) (Nat.add (Nat.add (Nat.mul 0x8000000000800000000 (rawField m 1 1 31)) (Nat.mul 0x10000000100000000000 (rawField m 1 1 32))) (Nat.add (Nat.mul 0x20000020000000000000 (rawField m 1 1 33)) (Nat.add (Nat.mul 0x40004000000000000000 (rawField m 1 1 34)) (Nat.mul 0x80800000000000000000 (rawField m 1 1 35))))))))

def aug (g a b x u : ℕ) :=
  Nat.add u (Nat.mul 32 (Nat.add (ae g a x) (Nat.mul 2 (ae g b x))))

def pay (g t a b x y la lb lx ly : ℕ) :=
  earned (packet t la lb (ae g a b)) (aug g a b x lx) (aug g a b y ly) (ae g x y)

def due (g t a b la lb : ℕ) :=
  owed (packet t la lb (ae g a b))
def pay4 (g t f x h i lf lx lh li : ℕ) :=
  (Nat.add (Nat.add (Nat.add (pay g t f x h i lf lx lh li) (Nat.add (pay g t f h x i lf lh lx li) (pay g t f i x h lf li lx lh))) (Nat.add (pay g t x f h i lx lf lh li) (Nat.add (pay g t x h f i lx lh lf li) (pay g t x i f h lx li lf lh)))) (Nat.add (Nat.add (pay g t h f x i lh lf lx li) (Nat.add (pay g t h x f i lh lx lf li) (pay g t h i f x lh li lf lx))) (Nat.add (pay g t i f x h li lf lx lh) (Nat.add (pay g t i x f h li lx lf lh) (pay g t i h f x li lh lf lx)))))
def payR (g a b c d e f x h i : ℕ) :=
  pay4 g (permAt tags5 (ae5 g a b c d e)) f x h i
    (al5 g a b c d e f) (al5 g a b c d e x) (al5 g a b c d e h) (al5 g a b c d e i)
def payG (g p : ℕ) :=
  payR g (permAt p 0) (permAt p 1) (permAt p 2) (permAt p 3) (permAt p 4) (permAt p 5) (permAt p 6) (permAt p 7) (permAt p 8)
def due4 (g t f x h i lf lx lh li : ℕ) :=
  (Nat.add (Nat.add (Nat.add (due g t f x lf lx) (Nat.add (due g t f h lf lh) (due g t f i lf li))) (Nat.add (due g t x f lx lf) (Nat.add (due g t x h lx lh) (due g t x i lx li)))) (Nat.add (Nat.add (due g t h f lh lf) (Nat.add (due g t h x lh lx) (due g t h i lh li))) (Nat.add (due g t i f li lf) (Nat.add (due g t i x li lx) (due g t i h li lh)))))
def dueR (g a b c d e f x h i : ℕ) :=
  due4 g (permAt tags5 (ae5 g a b c d e)) f x h i
    (al5 g a b c d e f) (al5 g a b c d e x) (al5 g a b c d e h) (al5 g a b c d e i)
def dueG (g p : ℕ) :=
  dueR g (permAt p 0) (permAt p 1) (permAt p 2) (permAt p 3) (permAt p 4) (permAt p 5) (permAt p 6) (permAt p 7) (permAt p 8)

/- Move the subtracted terms of the two Gram scores and all cut thresholds
to the right. The positive factor 72 scales the ordered cut sums relative
to the Gram scores. The computation needs only natural numbers. -/
def rightScore (g : ℕ) :=
  (totalN 84 fun i => fastG3 g (pres3 g i)) +
  (totalN 126 fun i => fastG5 g (pres5 g i)) + 72*(totalN 126 fun i => dueG g (pres5 g i))

def leftScore (g : ℕ) :=
  84*balance3 + 126*balance5 + 72*(totalN 126 fun i => payG g (pres5 g i))

def localCheck (m : ℕ) :=
  let g := inflate m
  matOK m g && (eachBelow 84 fun i => permOK 3 g i (pres3 g i)) &&
    (eachBelow 126 fun i => permOK 5 g i (pres5 g i)) &&
    decide (leftScore g < rightScore g)

def checkGraph (i : ℕ) := localCheck (maskAt cat9 i)
end U9.Eval

/- ## Algebraic identity for evaluating a weighted quadratic form -/
namespace U9.Eval
open Local Finset

def bulk (w n d : ℕ) (u : ℕ → ℕ) :=
  totalN n fun i => totalN n fun j => weight w n i j / d * u i * u j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 150000000 in
lemma poly5_eq (u : ℕ → ℕ) : poly5 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) =
    bulk wt5 6 11491200 u := by
  apply Nat.sub_eq_of_eq_add
  change (Nat.add (Nat.mul 9 (Nat.mul (Nat.add (Nat.add (u 0) (Nat.add (u 1) (u 2))) (Nat.add (u 3) (Nat.add (u 4) (u 5)))) (Nat.add (Nat.add (u 0) (Nat.add (u 1) (u 2))) (Nat.add (u 3) (Nat.add (u 4) (u 5)))))) (Nat.mul 288 (Nat.add (Nat.mul (u 0) (u 5)) (Nat.add (Nat.mul (u 1) (u 4)) (Nat.mul (u 2) (u 3)))))) = (0+(0+(1*u 0*u 0)+(9*u 0*u 1)+(9*u 0*u 2)+(9*u 0*u 3)+(9*u 0*u 4)+(153*u 0*u 5))+(0+(9*u 1*u 0)+(1*u 1*u 1)+(9*u 1*u 2)+(9*u 1*u 3)+(153*u 1*u 4)+(9*u 1*u 5))+(0+(9*u 2*u 0)+(9*u 2*u 1)+(1*u 2*u 2)+(153*u 2*u 3)+(9*u 2*u 4)+(9*u 2*u 5))+(0+(9*u 3*u 0)+(9*u 3*u 1)+(153*u 3*u 2)+(1*u 3*u 3)+(9*u 3*u 4)+(9*u 3*u 5))+(0+(9*u 4*u 0)+(153*u 4*u 1)+(9*u 4*u 2)+(9*u 4*u 3)+(1*u 4*u 4)+(9*u 4*u 5))+(0+(153*u 5*u 0)+(9*u 5*u 1)+(9*u 5*u 2)+(9*u 5*u 3)+(9*u 5*u 4)+(1*u 5*u 5))) + (Nat.mul 8 (Nat.add (Nat.add (Nat.mul (u 0) (u 0)) (Nat.add (Nat.mul (u 1) (u 1)) (Nat.mul (u 2) (u 2)))) (Nat.add (Nat.mul (u 3) (u 3)) (Nat.add (Nat.mul (u 4) (u 4)) (Nat.mul (u 5) (u 5))))))
  simp only [Nat.add_eq, Nat.mul_eq]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 150000000 in
lemma poly3_eq (u : ℕ → ℕ) : poly3 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) (u 8) (u 9) (u 10) (u 11) (u 12) (u 13) (u 14) (u 15) (u 16) (u 17) (u 18) (u 19) =
    bulk wt3 20 9313920 u := by
  apply Nat.sub_eq_of_eq_add
  change (Nat.add (Nat.add (Nat.mul 323 (Nat.mul (Nat.add (Nat.add (Nat.add (Nat.add (u 0) (u 1)) (Nat.add (u 2) (Nat.add (u 3) (u 4)))) (Nat.add (Nat.add (u 5) (u 6)) (Nat.add (u 7) (Nat.add (u 8) (u 9))))) (Nat.add (Nat.add (Nat.add (u 10) (u 11)) (Nat.add (u 12) (Nat.add (u 13) (u 14)))) (Nat.add (Nat.add (u 15) (u 16)) (Nat.add (u 17) (Nat.add (u 18) (u 19)))))) (Nat.add (Nat.add (Nat.add (Nat.add (u 0) (u 1)) (Nat.add (u 2) (Nat.add (u 3) (u 4)))) (Nat.add (Nat.add (u 5) (u 6)) (Nat.add (u 7) (Nat.add (u 8) (u 9))))) (Nat.add (Nat.add (Nat.add (u 10) (u 11)) (Nat.add (u 12) (Nat.add (u 13) (u 14)))) (Nat.add (Nat.add (u 15) (u 16)) (Nat.add (u 17) (Nat.add (u 18) (u 19)))))))) (Nat.mul 5168 (Nat.add (Nat.add (Nat.add (Nat.mul (u 0) (u 19)) (Nat.mul (u 1) (u 18))) (Nat.add (Nat.mul (u 2) (u 17)) (Nat.add (Nat.mul (u 3) (u 16)) (Nat.mul (u 4) (u 15))))) (Nat.add (Nat.add (Nat.mul (u 5) (u 14)) (Nat.mul (u 6) (u 13))) (Nat.add (Nat.mul (u 7) (u 12)) (Nat.add (Nat.mul (u 8) (u 11)) (Nat.mul (u 9) (u 10)))))))) (Nat.mul 136 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (u 0) (u 0)) (Nat.mul (u 1) (u 1))) (Nat.add (Nat.mul (u 2) (u 2)) (Nat.add (Nat.mul (u 3) (u 3)) (Nat.mul (u 4) (u 4))))) (Nat.add (Nat.add (Nat.mul (u 5) (u 5)) (Nat.mul (u 6) (u 6))) (Nat.add (Nat.mul (u 7) (u 7)) (Nat.add (Nat.mul (u 8) (u 8)) (Nat.mul (u 9) (u 9)))))) (Nat.add (Nat.add (Nat.add (Nat.mul (u 10) (u 10)) (Nat.mul (u 11) (u 11))) (Nat.add (Nat.mul (u 12) (u 12)) (Nat.add (Nat.mul (u 13) (u 13)) (Nat.mul (u 14) (u 14))))) (Nat.add (Nat.add (Nat.mul (u 15) (u 15)) (Nat.mul (u 16) (u 16))) (Nat.add (Nat.mul (u 17) (u 17)) (Nat.add (Nat.mul (u 18) (u 18)) (Nat.mul (u 19) (u 19))))))))) = (0+(0+(3*u 0*u 0)+(19*u 0*u 1)+(19*u 0*u 2)+(19*u 0*u 3)+(19*u 0*u 4)+(19*u 0*u 5)+(19*u 0*u 6)+(171*u 0*u 7)+(171*u 0*u 8)+(171*u 0*u 9)+(19*u 0*u 10)+(19*u 0*u 11)+(19*u 0*u 12)+(171*u 0*u 13)+(171*u 0*u 14)+(171*u 0*u 15)+(171*u 0*u 16)+(171*u 0*u 17)+(171*u 0*u 18)+(2907*u 0*u 19))+(0+(19*u 1*u 0)+(3*u 1*u 1)+(19*u 1*u 2)+(19*u 1*u 3)+(19*u 1*u 4)+(171*u 1*u 5)+(171*u 1*u 6)+(19*u 1*u 7)+(19*u 1*u 8)+(171*u 1*u 9)+(19*u 1*u 10)+(171*u 1*u 11)+(171*u 1*u 12)+(19*u 1*u 13)+(19*u 1*u 14)+(171*u 1*u 15)+(171*u 1*u 16)+(171*u 1*u 17)+(2907*u 1*u 18)+(171*u 1*u 19))+(0+(19*u 2*u 0)+(19*u 2*u 1)+(3*u 2*u 2)+(19*u 2*u 3)+(171*u 2*u 4)+(19*u 2*u 5)+(171*u 2*u 6)+(19*u 2*u 7)+(171*u 2*u 8)+(19*u 2*u 9)+(171*u 2*u 10)+(19*u 2*u 11)+(171*u 2*u 12)+(19*u 2*u 13)+(171*u 2*u 14)+(19*u 2*u 15)+(171*u 2*u 16)+(2907*u 2*u 17)+(171*u 2*u 18)+(171*u 2*u 19))+(0+(19*u 3*u 0)+(19*u 3*u 1)+(19*u 3*u 2)+(3*u 3*u 3)+(171*u 3*u 4)+(171*u 3*u 5)+(19*u 3*u 6)+(171*u 3*u 7)+(19*u 3*u 8)+(19*u 3*u 9)+(171*u 3*u 10)+(171*u 3*u 11)+(19*u 3*u 12)+(171*u 3*u 13)+(19*u 3*u 14)+(19*u 3*u 15)+(2907*u 3*u 16)+(171*u 3*u 17)+(171*u 3*u 18)+(171*u 3*u 19))+(0+(19*u 4*u 0)+(19*u 4*u 1)+(171*u 4*u 2)+(171*u 4*u 3)+(3*u 4*u 4)+(19*u 4*u 5)+(19*u 4*u 6)+(19*u 4*u 7)+(19*u 4*u 8)+(171*u 4*u 9)+(19*u 4*u 10)+(171*u 4*u 11)+(171*u 4*u 12)+(171*u 4*u 13)+(171*u 4*u 14)+(2907*u 4*u 15)+(19*u 4*u 16)+(19*u 4*u 17)+(171*u 4*u 18)+(171*u 4*u 19))+(0+(19*u 5*u 0)+(171*u 5*u 1)+(19*u 5*u 2)+(171*u 5*u 3)+(19*u 5*u 4)+(3*u 5*u 5)+(19*u 5*u 6)+(19*u 5*u 7)+(171*u 5*u 8)+(19*u 5*u 9)+(171*u 5*u 10)+(19*u 5*u 11)+(171*u 5*u 12)+(171*u 5*u 13)+(2907*u 5*u 14)+(171*u 5*u 15)+(19*u 5*u 16)+(171*u 5*u 17)+(19*u 5*u 18)+(171*u 5*u 19))+(0+(19*u 6*u 0)+(171*u 6*u 1)+(171*u 6*u 2)+(19*u 6*u 3)+(19*u 6*u 4)+(19*u 6*u 5)+(3*u 6*u 6)+(171*u 6*u 7)+(19*u 6*u 8)+(19*u 6*u 9)+(171*u 6*u 10)+(171*u 6*u 11)+(19*u 6*u 12)+(2907*u 6*u 13)+(171*u 6*u 14)+(171*u 6*u 15)+(171*u 6*u 16)+(19*u 6*u 17)+(19*u 6*u 18)+(171*u 6*u 19))+(0+(171*u 7*u 0)+(19*u 7*u 1)+(19*u 7*u 2)+(171*u 7*u 3)+(19*u 7*u 4)+(19*u 7*u 5)+(171*u 7*u 6)+(3*u 7*u 7)+(19*u 7*u 8)+(19*u 7*u 9)+(171*u 7*u 10)+(171*u 7*u 11)+(2907*u 7*u 12)+(19*u 7*u 13)+(171*u 7*u 14)+(171*u 7*u 15)+(19*u 7*u 16)+(171*u 7*u 17)+(171*u 7*u 18)+(19*u 7*u 19))+(0+(171*u 8*u 0)+(19*u 8*u 1)+(171*u 8*u 2)+(19*u 8*u 3)+(19*u 8*u 4)+(171*u 8*u 5)+(19*u 8*u 6)+(19*u 8*u 7)+(3*u 8*u 8)+(19*u 8*u 9)+(171*u 8*u 10)+(2907*u 8*u 11)+(171*u 8*u 12)+(171*u 8*u 13)+(19*u 8*u 14)+(171*u 8*u 15)+(171*u 8*u 16)+(19*u 8*u 17)+(171*u 8*u 18)+(19*u 8*u 19))+(0+(171*u 9*u 0)+(171*u 9*u 1)+(19*u 9*u 2)+(19*u 9*u 3)+(171*u 9*u 4)+(19*u 9*u 5)+(19*u 9*u 6)+(19*u 9*u 7)+(19*u 9*u 8)+(3*u 9*u 9)+(2907*u 9*u 10)+(171*u 9*u 11)+(171*u 9*u 12)+(171*u 9*u 13)+(171*u 9*u 14)+(19*u 9*u 15)+(171*u 9*u 16)+(171*u 9*u 17)+(19*u 9*u 18)+(19*u 9*u 19))+(0+(19*u 10*u 0)+(19*u 10*u 1)+(171*u 10*u 2)+(171*u 10*u 3)+(19*u 10*u 4)+(171*u 10*u 5)+(171*u 10*u 6)+(171*u 10*u 7)+(171*u 10*u 8)+(2907*u 10*u 9)+(3*u 10*u 10)+(19*u 10*u 11)+(19*u 10*u 12)+(19*u 10*u 13)+(19*u 10*u 14)+(171*u 10*u 15)+(19*u 10*u 16)+(19*u 10*u 17)+(171*u 10*u 18)+(171*u 10*u 19))+(0+(19*u 11*u 0)+(171*u 11*u 1)+(19*u 11*u 2)+(171*u 11*u 3)+(171*u 11*u 4)+(19*u 11*u 5)+(171*u 11*u 6)+(171*u 11*u 7)+(2907*u 11*u 8)+(171*u 11*u 9)+(19*u 11*u 10)+(3*u 11*u 11)+(19*u 11*u 12)+(19*u 11*u 13)+(171*u 11*u 14)+(19*u 11*u 15)+(19*u 11*u 16)+(171*u 11*u 17)+(19*u 11*u 18)+(171*u 11*u 19))+(0+(19*u 12*u 0)+(171*u 12*u 1)+(171*u 12*u 2)+(19*u 12*u 3)+(171*u 12*u 4)+(171*u 12*u 5)+(19*u 12*u 6)+(2907*u 12*u 7)+(171*u 12*u 8)+(171*u 12*u 9)+(19*u 12*u 10)+(19*u 12*u 11)+(3*u 12*u 12)+(171*u 12*u 13)+(19*u 12*u 14)+(19*u 12*u 15)+(171*u 12*u 16)+(19*u 12*u 17)+(19*u 12*u 18)+(171*u 12*u 19))+(0+(171*u 13*u 0)+(19*u 13*u 1)+(19*u 13*u 2)+(171*u 13*u 3)+(171*u 13*u 4)+(171*u 13*u 5)+(2907*u 13*u 6)+(19*u 13*u 7)+(171*u 13*u 8)+(171*u 13*u 9)+(19*u 13*u 10)+(19*u 13*u 11)+(171*u 13*u 12)+(3*u 13*u 13)+(19*u 13*u 14)+(19*u 13*u 15)+(19*u 13*u 16)+(171*u 13*u 17)+(171*u 13*u 18)+(19*u 13*u 19))+(0+(171*u 14*u 0)+(19*u 14*u 1)+(171*u 14*u 2)+(19*u 14*u 3)+(171*u 14*u 4)+(2907*u 14*u 5)+(171*u 14*u 6)+(171*u 14*u 7)+(19*u 14*u 8)+(171*u 14*u 9)+(19*u 14*u 10)+(171*u 14*u 11)+(19*u 14*u 12)+(19*u 14*u 13)+(3*u 14*u 14)+(19*u 14*u 15)+(171*u 14*u 16)+(19*u 14*u 17)+(171*u 14*u 18)+(19*u 14*u 19))+(0+(171*u 15*u 0)+(171*u 15*u 1)+(19*u 15*u 2)+(19*u 15*u 3)+(2907*u 15*u 4)+(171*u 15*u 5)+(171*u 15*u 6)+(171*u 15*u 7)+(171*u 15*u 8)+(19*u 15*u 9)+(171*u 15*u 10)+(19*u 15*u 11)+(19*u 15*u 12)+(19*u 15*u 13)+(19*u 15*u 14)+(3*u 15*u 15)+(171*u 15*u 16)+(171*u 15*u 17)+(19*u 15*u 18)+(19*u 15*u 19))+(0+(171*u 16*u 0)+(171*u 16*u 1)+(171*u 16*u 2)+(2907*u 16*u 3)+(19*u 16*u 4)+(19*u 16*u 5)+(171*u 16*u 6)+(19*u 16*u 7)+(171*u 16*u 8)+(171*u 16*u 9)+(19*u 16*u 10)+(19*u 16*u 11)+(171*u 16*u 12)+(19*u 16*u 13)+(171*u 16*u 14)+(171*u 16*u 15)+(3*u 16*u 16)+(19*u 16*u 17)+(19*u 16*u 18)+(19*u 16*u 19))+(0+(171*u 17*u 0)+(171*u 17*u 1)+(2907*u 17*u 2)+(171*u 17*u 3)+(19*u 17*u 4)+(171*u 17*u 5)+(19*u 17*u 6)+(171*u 17*u 7)+(19*u 17*u 8)+(171*u 17*u 9)+(19*u 17*u 10)+(171*u 17*u 11)+(19*u 17*u 12)+(171*u 17*u 13)+(19*u 17*u 14)+(171*u 17*u 15)+(19*u 17*u 16)+(3*u 17*u 17)+(19*u 17*u 18)+(19*u 17*u 19))+(0+(171*u 18*u 0)+(2907*u 18*u 1)+(171*u 18*u 2)+(171*u 18*u 3)+(171*u 18*u 4)+(19*u 18*u 5)+(19*u 18*u 6)+(171*u 18*u 7)+(171*u 18*u 8)+(19*u 18*u 9)+(171*u 18*u 10)+(19*u 18*u 11)+(19*u 18*u 12)+(171*u 18*u 13)+(171*u 18*u 14)+(19*u 18*u 15)+(19*u 18*u 16)+(19*u 18*u 17)+(3*u 18*u 18)+(19*u 18*u 19))+(0+(2907*u 19*u 0)+(171*u 19*u 1)+(171*u 19*u 2)+(171*u 19*u 3)+(171*u 19*u 4)+(171*u 19*u 5)+(171*u 19*u 6)+(19*u 19*u 7)+(19*u 19*u 8)+(19*u 19*u 9)+(171*u 19*u 10)+(171*u 19*u 11)+(171*u 19*u 12)+(19*u 19*u 13)+(19*u 19*u 14)+(19*u 19*u 15)+(19*u 19*u 16)+(19*u 19*u 17)+(19*u 19*u 18)+(3*u 19*u 19))) + (Nat.mul 152 (Nat.add (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.add (u 0) (u 1)) (Nat.add (u 2) (Nat.add (u 3) (u 4)))) (Nat.add (Nat.add (u 5) (u 6)) (Nat.add (u 7) (Nat.add (u 8) (u 9))))) (Nat.add (Nat.add (Nat.add (u 0) (u 1)) (Nat.add (u 2) (Nat.add (u 3) (u 4)))) (Nat.add (Nat.add (u 5) (u 6)) (Nat.add (u 7) (Nat.add (u 8) (u 9)))))) (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.add (u 0) (u 1)) (Nat.add (u 2) (Nat.add (u 3) (u 10)))) (Nat.add (Nat.add (u 11) (u 12)) (Nat.add (u 13) (Nat.add (u 14) (u 15))))) (Nat.add (Nat.add (Nat.add (u 0) (u 1)) (Nat.add (u 2) (Nat.add (u 3) (u 10)))) (Nat.add (Nat.add (u 11) (u 12)) (Nat.add (u 13) (Nat.add (u 14) (u 15)))))) (Nat.mul (Nat.add (Nat.add (Nat.add (u 0) (u 4)) (Nat.add (u 5) (Nat.add (u 6) (u 10)))) (Nat.add (Nat.add (u 11) (u 12)) (Nat.add (u 16) (Nat.add (u 17) (u 18))))) (Nat.add (Nat.add (Nat.add (u 0) (u 4)) (Nat.add (u 5) (Nat.add (u 6) (u 10)))) (Nat.add (Nat.add (u 11) (u 12)) (Nat.add (u 16) (Nat.add (u 17) (u 18)))))))) (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.add (u 1) (u 4)) (Nat.add (u 7) (Nat.add (u 8) (u 10)))) (Nat.add (Nat.add (u 13) (u 14)) (Nat.add (u 16) (Nat.add (u 17) (u 19))))) (Nat.add (Nat.add (Nat.add (u 1) (u 4)) (Nat.add (u 7) (Nat.add (u 8) (u 10)))) (Nat.add (Nat.add (u 13) (u 14)) (Nat.add (u 16) (Nat.add (u 17) (u 19)))))) (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.add (u 2) (u 5)) (Nat.add (u 7) (Nat.add (u 9) (u 11)))) (Nat.add (Nat.add (u 13) (u 15)) (Nat.add (u 16) (Nat.add (u 18) (u 19))))) (Nat.add (Nat.add (Nat.add (u 2) (u 5)) (Nat.add (u 7) (Nat.add (u 9) (u 11)))) (Nat.add (Nat.add (u 13) (u 15)) (Nat.add (u 16) (Nat.add (u 18) (u 19)))))) (Nat.mul (Nat.add (Nat.add (Nat.add (u 3) (u 6)) (Nat.add (u 8) (Nat.add (u 9) (u 12)))) (Nat.add (Nat.add (u 14) (u 15)) (Nat.add (u 17) (Nat.add (u 18) (u 19))))) (Nat.add (Nat.add (Nat.add (u 3) (u 6)) (Nat.add (u 8) (Nat.add (u 9) (u 12)))) (Nat.add (Nat.add (u 14) (u 15)) (Nat.add (u 17) (Nat.add (u 18) (u 19))))))))))
  simp only [Nat.add_eq, Nat.mul_eq]
  ring
end U9.Eval

/- ## Carry bound for the weighted product before extracting the middle digit -/
namespace U9.Eval
open Finset Local

lemma mod_sum {α : Type} {m : ℕ} (s : Finset α) {f g : α → ℕ}
    (h : ∀ i, f i ≡ g i [MOD m]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a).add ih

lemma digit_of_congr {b n x : ℕ} (hb : 0 < b) (f : ℕ → ℕ)
    (hc : trunc b (n+1) f ≡ x [MOD b^(n+1)]) (hl : ∀ i < n+1, f i < b) :
    digit b x n = f n := by
  unfold Nat.ModEq at hc
  rw [Nat.mod_eq_of_lt (trunc_lt hb _ hl)] at hc
  rw [digit, ← Nat.mod_mul_right_div_self, ← pow_succ, ← hc, trunc_succ,
    Nat.add_mul_div_left _ _ (pow_pos hb _),
    Nat.div_eq_of_lt (trunc_lt hb _ (fun i hi => hl i (by omega))), zero_add]

lemma column_small {x y : ℕ} (hx : good x = true) (hy : good y = true) {i : ℕ} (hi : i < 34) :
    column (2^80) x y i ≤ 34 * 536870912 * 536870912 := by
  unfold column
  calc
    _ ≤ ∑ _j ∈ range (i+1), 536870912 * 536870912 := by
      refine sum_le_sum fun j hj => ?_
      rw [← limb_eq, ← limb_eq]
      rw [mem_range] at hj
      have a := good_eq hx j (by omega)
      have b := good_eq hy (i-j) (by omega)
      exact Nat.mul_le_mul (by omega) (by omega)
    _ ≤ _ := by rw [sum_const, card_range, smul_eq_mul]; omega

lemma bulk_digit {n : ℕ} (w : Fin n → Fin n → ℕ) (u : Fin n → ℕ)
    (hw : (∑ i, ∑ j, w i j) ≤ 92400) (hu : ∀ i, good (u i) = true) :
    limb (∑ i, ∑ j, w i j * u i * u j) 33 = ∑ i, ∑ j, w i j * product (u i) (u j) := by
  let c (r : ℕ) := ∑ i, ∑ j, w i j * column (2^80) (u i) (u j) r
  have hl (r : ℕ) (hr : r < 34) : c r < 2^80 := by
    calc
      _ ≤ ∑ i, ∑ j, w i j * (34 * 536870912 * 536870912) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_
        exact column_small (hu _) (hu _) hr
      _ < _ := by simp only [← sum_mul]; omega
  have hc : trunc (2^80) 34 c ≡ ∑ i, ∑ j, w i j * u i * u j [MOD (2^80)^34] := by
    have hd : trunc (2^80) 34 c = ∑ i, ∑ j, w i j *
        trunc (2^80) 34 (column (2^80) (u i) (u j)) := by
      simp only [trunc, c, sum_mul, mul_sum, Nat.mul_assoc]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    rw [hd]
    refine mod_sum _ fun i => mod_sum _ fun j => ?_
    rw [Nat.mul_assoc]
    exact (trunc_prod _ _ _ _).mul_left _
  rw [limb_eq, digit_of_congr (by decide) c hc hl]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [product_eq (hu _) (hu _)]
  simp only [limb_eq, column]

def scaledMass (w n d : ℕ) :=
  totalN n fun i => totalN n fun j => weight w n i j / d

def exactWeights (w n d : ℕ) :=
  eachBelow n fun i => eachBelow n fun j => weight w n i j == d * (weight w n i j / d)

lemma bulk_correct {w n d : ℕ} (hm : scaledMass w n d ≤ 92400)
    (hd : exactWeights w n d = true) (u : ℕ → ℕ) (hu : ∀ i < n, good (u i) = true) :
    d * limb (bulk w n d u) 33 = quadratic w n u := by
  simp only [scaledMass, totalN_eq] at hm
  simp only [exactWeights, eachBelow_iff, beq_iff_eq] at hd
  simp only [bulk, quadratic, totalN_eq, Nat.mul_eq]
  rw [bulk_digit (fun i j : Fin n => weight w n i.val j.val / d)
    (fun i => u i.val) hm (fun i => hu i i.isLt)]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← Nat.mul_assoc, ← hd i i.isLt j j.isLt]
  rfl

end U9.Eval

/- ## The fast forms agree with the full double sums -/
namespace U9.Eval
open Local

lemma u3_eq (u : ℕ → ℕ) (hu : ∀ i < 20, good (u i) = true) :
    u3 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) (u 8) (u 9) (u 10) (u 11) (u 12) (u 13) (u 14) (u 15) (u 16) (u 17) (u 18) (u 19) = quadratic wt3 20 u := by
  rw [u3, poly3_eq u]
  exact bulk_correct (d := 9313920) (by decide +kernel) (by decide +kernel) u hu

lemma obs3_ok (g : Adj) {t : ℕ} (ht : t < 3) (i : ℕ) :
    good (obs3 g t i) = true := by
  unfold obs3 probe3
  exact vec_ok (sw3 ht (neigh_lt g 3 _) (neigh_lt g 3 _) (neigh_lt g 3 _) _ _ _).1.1

lemma u5_eq (u : ℕ → ℕ) (hu : ∀ i < 6, good (u i) = true) :
    u5 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) = quadratic wt5 6 u := by
  rw [u5, poly5_eq u]
  exact bulk_correct (d := 11491200) (by decide +kernel) (by decide +kernel) u hu

lemma obs5_ok (g : Adj) {t : ℕ} (ht : t < 14) (i : ℕ) :
    good (obs5 g t i) = true := by
  unfold obs5 probe5
  exact vec_ok (sw5 ht (neigh_lt g 5 _) (neigh_lt g 5 _) _).1
end U9.Eval

/- ## The packed adjacency matrix and its induced roots -/
namespace U9.Eval
open Local Finset SimpleGraph

def lab (p i : ℕ) := permAt p (i % 9)
def view (g p : ℕ) : Adj := fun i j => ae g (lab p i) (lab p j) == 1

lemma ae_value (g p i j : ℕ) :
    ae g (lab p i) (lab p j) = (view g p i j).toNat := by
  unfold view
  have h : ae g (lab p i) (lab p j) ≤ 1 := Nat.and_le_right
  generalize ae g (lab p i) (lab p j) = a at *
  interval_cases a <;> decide

lemma bool_mask (b : Bool) (z : ℕ) : (if b then z else 0) = z*b.toNat := by
  cases b <;> simp

lemma al3_eq (g p i : ℕ) :
    al3 g (lab p 0) (lab p 1) (lab p 2) (lab p i) = neighbors (view g p) 3 i := by
  simp only [neighbors, sumN, bool_mask, al3, ae_value, Nat.mul_eq, Nat.add_eq]
  ring

lemma al5_eq (g p i : ℕ) :
    al5 g (lab p 0) (lab p 1) (lab p 2) (lab p 3) (lab p 4) (lab p i) =
      neighbors (view g p) 5 i := by
  simp only [neighbors, sumN, bool_mask, al5, al3, ae_value, Nat.mul_eq, Nat.add_eq]
  ring

lemma ae3_eq (g p i j k : ℕ) :
    ae3 g (lab p i) (lab p j) (lab p k) =
      bit3 (view g p i j) (view g p i k) (view g p j k) := by
  simp only [ae3, ae_value, bit3, Nat.mul_eq, Nat.add_eq, add_assoc]

lemma head3_eq (g p : ℕ) : head3 g p = root (view g p) 3 := by
  change ae3 g (lab p 0) (lab p 1) (lab p 2) = _
  simp only [ae3, ae_value, root, neighbors, sumN, bool_mask, Nat.add_eq, Nat.mul_eq]
  norm_num
  ring

lemma head5_eq (g p : ℕ) : head5 g p = root (view g p) 5 := by
  change ae5 g (lab p 0) (lab p 1) (lab p 2) (lab p 3) (lab p 4) = _
  simp only [ae5, al3, ae3, ae_value, root, neighbors, sumN, bool_mask, Nat.add_eq, Nat.mul_eq]
  norm_num
  ring

def tagAt (k h : ℕ) := permAt (if k = 3 then tags3 else tags5) h

lemma tagTable {k : ℕ} (hk : k = 3 ∨ k = 5) :
    (eachBelow (2^(k.choose 2)) fun h =>
      (decide (tagAt k h < 15) == canon k h) &&
      (!canon k h || tagAt k h == tag k h)) = true := by
  rcases hk with rfl|rfl <;> decide +kernel

lemma tagAt_eq {k : ℕ} (hk : k = 3 ∨ k = 5) (g : Adj)
    (hg : canon k (root g k) = true) : tagAt k (root g k) = tag k (root g k) := by
  have h := (eachBelow_iff _ _).mp (tagTable hk) _ (root_lt g k)
  rw [Bool.and_eq_true] at h
  simpa only [hg, Bool.not_true, Bool.false_or, beq_iff_eq] using h.2

lemma permOK_spec {k g i p : ℕ} (hk : k = 3 ∨ k = 5) (hp : permOK k g i p = true) :
    occupied p 9 = 511 ∧ occupied p k = subsetAt k i ∧ canon k (root (view g p) k) = true := by
  simp only [permOK, Bool.and_eq_true, beq_iff_eq] at hp
  have occ : (if k = 3 then occ3 p else occ5 p) = occupied p k := by
    rcases hk with rfl|rfl <;> rfl
  rw [occ] at hp
  refine ⟨hp.1.1, hp.1.2, ?_⟩
  have h := (eachBelow_iff _ _).mp (tagTable hk) _ (root_lt (view g p) k)
  rw [Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.1]
  rcases hk with rfl|rfl
  · rw [← head3_eq]
    exact hp.2
  · rw [← head5_eq]
    exact hp.2
end U9.Eval

/- ## Soundness of the local score evaluators -/
namespace U9.Eval
open Local Finset SimpleGraph

lemma tag3_eq {g p : ℕ} (hc : canon 3 (root (view g p) 3) = true) :
    permAt tags3 (ae3 g (lab p 0) (lab p 1) (lab p 2)) = tag 3 (root (view g p) 3) := by
  change tagAt 3 (head3 g p) = _
  rw [head3_eq, tagAt_eq (by decide) _ hc]

lemma fastG3_eq {g p : ℕ} (hc : canon 3 (root (view g p) 3) = true) :
    fastG3 g p = raw3 (view g p) := by
  change fastR3 g (lab p 0) (lab p 1) (lab p 2) (lab p 3) (lab p 4) (lab p 5) (lab p 6) (lab p 7) (lab p 8) = _
  rw [fastR3, tag3_eq hc]
  simp only [fastSet3, al3_eq, ae3_eq]
  exact u3_eq (obs3 (view g p) (tag 3 (root (view g p) 3)))
    (fun i _ => obs3_ok (view g p) (tag_lt3 hc) i)

lemma tag5_eq {g p : ℕ} (hc : canon 5 (root (view g p) 5) = true) :
    permAt tags5 (ae5 g (lab p 0) (lab p 1) (lab p 2) (lab p 3) (lab p 4)) = tag 5 (root (view g p) 5) := by
  change tagAt 5 (head5 g p) = _
  rw [head5_eq, tagAt_eq (by decide) _ hc]

lemma fastG5_eq {g p : ℕ} (hc : canon 5 (root (view g p) 5) = true) :
    fastG5 g p = raw5 (view g p) := by
  change fastR5 g (lab p 0) (lab p 1) (lab p 2) (lab p 3) (lab p 4) (lab p 5) (lab p 6) (lab p 7) (lab p 8) = _
  rw [fastR5, tag5_eq hc]
  simp only [fastSet5, al5_eq, ae_value]
  exact u5_eq (obs5 (view g p) (tag 5 (root (view g p) 5)))
    (fun i _ => obs5_ok (view g p) (tag_lt5 hc) i)

lemma sum12 (f : Fin 12 → ℤ) : ∑ i, f i =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

lemma fastCut_eq {g p : ℕ} (hc : canon 5 (root (view g p) 5) = true) :
    (payG g p : ℤ) - dueG g p = scoreCut (view g p) := by
  change (payR g (lab p 0) (lab p 1) (lab p 2) (lab p 3) (lab p 4) (lab p 5) (lab p 6) (lab p 7) (lab p 8) : ℤ) - dueR g (lab p 0) (lab p 1) (lab p 2) (lab p 3) (lab p 4) (lab p 5) (lab p 6) (lab p 7) (lab p 8) = _
  rw [payR, dueR, tag5_eq hc, scoreCut, sum12]
  simp only [pay4, due4, pay, due, aug, al5_eq, ae_value, evalRule, rulesAt, cNet, extra,
    Nat.add_eq, Nat.mul_eq, Nat.cast_add, add_sub_add_comm, add_assoc]
  rfl

end U9.Eval

/- ## Every collection of valid presentations counts each root set once -/
namespace U9.Eval
open Local SimpleGraph Finset

lemma occupied_iff (w k i : ℕ) :
    (occupied w k).testBit i = true ↔ ∃ j < k, permAt w j = i := by
  induction k with
  | zero => simp [occupied]
  | succ k ih =>
    change ((occupied w k) ||| (1 <<< permAt w k)).testBit i = true ↔ _
    rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    simp only [Bool.or_eq_true, ih, decide_eq_true_eq]
    constructor
    · rintro (⟨j,h,hj⟩ | h)
      · exact ⟨j, by omega, hj⟩
      · exact ⟨k, by omega, h⟩
    · rintro ⟨j,h,hj⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hj'|rfl
      · exact .inl ⟨j,hj',hj⟩
      · exact .inr hj

lemma choose_perm {w : ℕ} (hw : occupied w 9 = 511) :
    ∃ p : Equiv.Perm (Fin 9), ∀ i, (p i).val = permAt w i.val := by

  have hb (i : Fin 9) : permAt w i.val < 9 := by
    have h := (occupied_iff w 9 (permAt w i.val)).mpr ⟨i.val, i.isLt, rfl⟩
    rw [hw, show (511 : ℕ) = 2^9-1 by decide, Nat.testBit_two_pow_sub_one] at h
    exact of_decide_eq_true h
  let f : Fin 9 → Fin 9 := fun i => ⟨permAt w i.val, hb i⟩
  have h : Function.Surjective f := by
    intro i
    have hi : (occupied w 9).testBit i.val = true := by
      rw [hw, show (511:ℕ) = 2^9-1 by decide, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true i.isLt
    obtain ⟨j,hj,hji⟩ := (occupied_iff ..).mp hi
    exact ⟨⟨j,hj⟩, Fin.ext hji⟩
  exact ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp h), fun _ => rfl⟩

lemma view_eq {m a w : ℕ} (ha : matOK m a = true) {p : Equiv.Perm (Fin 9)}
    (hp : ∀ i, (p i).val = permAt w i.val) :
    view a w = ofGraph ((maskGraph 9 m).comap p.toEmbedding) := by
  simp only [matOK, eachBelow_iff, beq_iff_eq] at ha
  funext i j
  let x : Fin 9 := Fin.ofNat 9 i
  let y : Fin 9 := Fin.ofNat 9 j
  apply Bool.eq_iff_iff.mpr
  have hg (G : SimpleGraph (Fin 9)) : ofGraph G i j = true ↔ G.Adj x y := by
    simp [ofGraph, x, y]
  rw [hg]
  change (ae a (permAt w x.val) (permAt w y.val) == 1) = true ↔
    edgeBit m (p x).val (p y).val = true
  rw [← hp, ← hp, ha _ (p x).isLt _ (p y).isLt]
  cases edgeBit m (p x).val (p y).val <;> decide

def rootSet (k : ℕ) (p : Equiv.Perm (Fin 9)) : Finset (Fin 9) :=
  (univ.filter (fun j : Fin 9 => j.val < k)).map p.toEmbedding

lemma rootSet_mem {k : ℕ} (hk : k = 3 ∨ k = 5) (p : Equiv.Perm (Fin 9)) :
    rootSet k p ∈ univ.powersetCard k := by
  rw [mem_powersetCard]
  refine ⟨subset_univ _, ?_⟩
  rw [rootSet, card_map]
  rcases hk with rfl|rfl <;> decide

lemma rootSet_test {w k r : ℕ} {p : Equiv.Perm (Fin 9)}
    (hp : ∀ i, (p i).val = permAt w i.val)
    (hk : k ≤ 9) (hr : occupied w k = subsetAt k r) (i : ℕ) :
    (subsetAt k r).testBit i = true ↔ ∃ j ∈ rootSet k p, j.val = i := by
  rw [← hr, occupied_iff]
  simp only [rootSet, mem_map, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨j,hj,h⟩
    let x : Fin 9 := ⟨j,by omega⟩
    exact ⟨p x, ⟨x,hj,rfl⟩, (hp x).trans h⟩
  · rintro ⟨_, ⟨j,hj,rfl⟩, h⟩
    exact ⟨j.val,hj,(hp j).symm.trans h⟩

def maskSorted (k d : ℕ) :=
  eachBelow d fun j => eachBelow j fun i => decide (subsetAt k i < subsetAt k j)

lemma sorted3 : maskSorted 3 84 = true := by decide +kernel
lemma sorted5 : maskSorted 5 126 = true := by decide +kernel

lemma sumEval_sound {m a k d : ℕ} {v : ℕ → ℕ}
    (hk : k = 3 ∨ k = 5) (hd : d = Nat.choose 9 k)
    (hs : maskSorted k d = true) (ha : matOK m a = true)
    (hv : (eachBelow d fun i => permOK k a i (v i)) = true) (f : Adj → ℤ) :
    ∃ p : Finset (Fin 9) → Equiv.Perm (Fin 9),
      (∀ t ∈ univ.powersetCard k, valid k (maskGraph 9 m) (p t) ∧ rootSet k (p t) = t) ∧
      (∑ r : Fin d, f (view a (v r.val))) = ∑ t ∈ univ.powersetCard k,
        f (ofGraph ((maskGraph 9 m).comap (p t).toEmbedding)) := by
  have ho (i : ℕ) (hi : i < d) := permOK_spec hk ((eachBelow_iff _ _).mp hv i hi)
  simp only [maskSorted, eachBelow_iff, decide_eq_true_eq] at hs
  choose p hp using fun r : Fin d => choose_perm (ho r.val r.isLt).1
  have hrow (r : Fin d) (i : ℕ) :
      (subsetAt k r.val).testBit i = true ↔ ∃ j ∈ rootSet k (p r), j.val = i :=
    rootSet_test (hp r) (by omega) (ho r.val r.isLt).2.1 i
  let E : Fin d → ↥(univ.powersetCard k : Finset (Finset (Fin 9))) :=
    fun r => ⟨rootSet k (p r), rootSet_mem hk _⟩
  have inj : Function.Injective E := by
    intro r s hrs
    have eq : rootSet k (p r) = rootSet k (p s) := congrArg Subtype.val hrs
    have eqm : subsetAt k r.val = subsetAt k s.val := by
      apply Nat.eq_of_testBit_eq
      intro i
      apply Bool.eq_iff_iff.mpr
      rw [hrow r i, hrow s i, eq]
    rcases lt_trichotomy r.val s.val with h|h|h
    · exact ((hs s.val s.isLt r.val h).ne eqm).elim
    · exact Fin.ext h
    · exact ((hs r.val r.isLt s.val h).ne eqm.symm).elim
  let e := Equiv.ofBijective E ((Fintype.bijective_iff_injective_and_card E).mpr
    ⟨inj, by simp [hd]⟩)
  let q : Finset (Fin 9) → Equiv.Perm (Fin 9) := fun t =>
    if ht : t ∈ univ.powersetCard k then p (e.symm ⟨t,ht⟩) else Equiv.refl _
  have qp (r : Fin d) : q (e r).val = p r := by
    dsimp only [q]
    rw [dif_pos (e r).property]
    simp
  refine ⟨q, ?_, ?_⟩
  · intro t ht
    suffices ∀ u : ↥(univ.powersetCard k : Finset (Finset (Fin 9))),
        valid k (maskGraph 9 m) (q u.val) ∧ rootSet k (q u.val) = u.val from
      this ⟨t,ht⟩
    intro u
    obtain ⟨r,rfl⟩ := e.surjective u
    rw [qp]
    refine ⟨?_, rfl⟩
    unfold valid
    rw [← view_eq ha (hp r)]
    exact (ho r.val r.isLt).2.2
  · let F (t : Finset (Fin 9)) := f (ofGraph ((maskGraph 9 m).comap (q t).toEmbedding))
    change (∑ r : Fin d, f (view a (v r.val))) = ∑ t ∈ univ.powersetCard k, F t
    refine sum_bij (fun r _ => (e r).val) (fun r _ => (e r).property) ?_ ?_ ?_
    · intro r _ s _ he
      exact e.injective (Subtype.ext he)
    · intro t ht
      obtain ⟨r,hr⟩ := e.surjective ⟨t,ht⟩
      exact ⟨r,mem_univ _, congrArg Subtype.val hr⟩
    intro r _
    dsimp only [F]
    rw [qp, view_eq ha (hp r)]

end U9.Eval

/- ## Passing from the combined integer comparison to a contradiction -/
namespace U9.Eval
open Local SimpleGraph Finset

def combined (g : Adj) : ℤ := score5 g + 72 * scoreCut g

lemma score3_total {g : ℕ} (h : (eachBelow 84 fun i => permOK 3 g i (pres3 g i)) = true) :
    (∑ i : Fin 84, score3 (view g (pres3 g i))) =
      84 * (balance3 : ℤ) - (totalN 84 fun i => fastG3 g (pres3 g i) : ℕ) := by
  rw [totalN_eq, Nat.cast_sum]
  have hp (i : Fin 84) := fastG3_eq
    (permOK_spec (.inl rfl) ((eachBelow_iff _ _).mp h i i.isLt)).2.2
  simp only [score3, hp, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]

lemma score5_total {g : ℕ} (h : (eachBelow 126 fun i => permOK 5 g i (pres5 g i)) = true) :
    (∑ i : Fin 126, combined (view g (pres5 g i))) =
      126 * (balance5 : ℤ) - (totalN 126 fun i => fastG5 g (pres5 g i) : ℕ) +
      72 * ((totalN 126 (fun i => payG g (pres5 g i)) : ℤ) -
        (totalN 126 fun i => dueG g (pres5 g i) : ℕ)) := by
  have hc (i : Fin 126) :=
    (permOK_spec (.inr rfl) ((eachBelow_iff _ _).mp h i i.isLt)).2.2
  have hp (i : Fin 126) := fastG5_eq (hc i)
  have hm (i : Fin 126) := fastCut_eq (hc i)
  simp only [combined, score5, ← hm, hp, totalN_eq, Nat.cast_sum, sum_add_distrib,
    ← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]

lemma localCheck_sound {m : ℕ} (h : localCheck m = true) :
    locallyNegative (fun H => score3 (ofGraph H)) (fun H => combined (ofGraph H))
      valid (maskGraph 9 m) := by
  simp only [localCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,h3⟩,h5⟩,hneg⟩ := h
  obtain ⟨p, hp, ep⟩ := sumEval_sound (.inl rfl) (by decide) sorted3 ha h3 score3
  obtain ⟨q, hq, eq⟩ := sumEval_sound (.inr rfl) (by decide) sorted5 ha h5 combined
  refine ⟨p,q,hp,hq,?_⟩
  rw [← ep, ← eq, score3_total h3, score5_total h5]
  unfold leftScore rightScore at hneg
  omega

lemma contradiction9 (hall : ∀ i < 1897, checkGraph i = true)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hg : G.CliqueFree 3) (hb : ¬SixRoots.Has G 6) : False := by
  have h5 := liftAdd 1 72 (square_lift5 G) (cut_lift G hg hb)
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at h5
  exact transfer_9 cov9 (fun i => localCheck_sound (hall _ i.isLt)) hg (square_lift3 G) h5

end U9.Eval

/- ## Bounded-memory checks of the finite inequality -/
namespace U9.Eval
open Local

lemma halves {f : ℕ → Bool} {a b : ℕ}
    (l : part f a ((a+b)/2) = true) (r : part f ((a+b)/2) b = true) :
    part f a b = true := part.join l r

end U9.Eval

#print axioms U9.Eval.fastCut_eq
#print axioms U9.Eval.bulk_correct
#print axioms U9.Eval.localCheck_sound
#print axioms U9.Eval.contradiction9
