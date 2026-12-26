(set-option :smt.mbqi false)
(set-option :smt.case_split 3)
(set-option :smt.arith.solver 2)
(set-option :rewriter.sort_disjunctions false)
(declare-sort Poly 0)
(declare-fun I (Int) Poly)
(declare-fun B (Bool) Poly)
(declare-fun unI (Poly) Int)
(declare-fun unB (Poly) Bool)
(declare-sort Type 0)
(declare-const INT Type)
(declare-const USIZE Type)
(declare-fun CONST_INT (Int) Type)
(declare-sort Dcr 0)
(declare-const v Dcr)
(declare-fun ARRAY (Dcr Type Dcr Type) Type)
(declare-fun MUTREF (Dcr Type) Type)
(declare-fun has_type (Poly Type) Bool)
(declare-fun v2 (Poly) Poly)
(assert (forall ((m Poly) (d Dcr) (t2 Type)) (! (has_type (v2 m) t2) :pattern ((MUTREF d t2) (v2 m)))))
(assert (forall ((x Bool)) (! (= x (unB (B x))) :pattern ((B x)))))
(declare-fun Add (Int Int) Int)
(assert (forall ((x Int) (y Int)) (! (= (Add x y) (+ x y)) :pattern ((Add x y)))))
(declare-fun has_resolved (Dcr Type Poly) Bool)
(declare-sort v3 0)
(declare-sort v4 0)
(declare-sort v5 0)
(declare-sort v6 0)
(declare-sort v7 0)
(declare-sort v8 0)
(declare-sort v9 0)
(declare-sort v10 0)
(declare-sort v11 0)
(declare-sort v12 0)
(declare-sort v13 0)
(declare-sort Thread 0)
(declare-sort Queue 0)
(declare-sort Fixed 0)
(declare-datatypes
  ((Option 0) (State 0) (Abs 0) (tuple2 0))
  (((None) (Some (v0 Poly)))
    ((Running (v02 Int)) (Faulted))
    ((Abs2
        (regs v10)
        (spaces v5)
        (caps v9)
        (stopping v4)
        (ready v8)
        (endpoints v11)
        (current v6)
        (maps v3)
        (homes v7)
        (fixed Fixed)))
    ((tuple22 (v03 Poly) (v1 Poly)))))
(declare-fun v04 (Dcr Type Option) Poly)
(declare-fun v05 (State) Int)
(declare-fun prev (Thread) Option)
(declare-fun items (Queue) v5)
(declare-fun states (Abs) v12)
(declare-fun current2 (Abs) v6)
(declare-fun v14 (tuple2) Poly)
(declare-const State2 Type)
(declare-const Thread2 Type)
(declare-const Queue2 Type)
(declare-fun boxv (v5) Poly)
(declare-fun boxv2 (v6) Poly)
(declare-fun boxv3 (v12) Poly)
(declare-fun boxv4 (v13) Poly)
(declare-fun unboxv (Poly) v13)
(declare-fun unboxOption (Poly) Option)
(declare-fun unboxState (Poly) State)
(declare-fun unboxThread (Poly) Thread)
(declare-fun boxQueue (Queue) Poly)
(declare-fun unboxQueue (Poly) Queue)
(declare-fun boxAbs (Abs) Poly)
(declare-fun unboxAbs (Poly) Abs)
(declare-fun boxtuple2 (tuple2) Poly)
(declare-fun unboxtuple2 (Poly) tuple2)
(assert (forall ((x Poly)) (= x (boxv4 (unboxv x)))))
(assert (forall ((x Poly)) (! (= x (boxQueue (unboxQueue x))) :pattern ((has_type x Queue2)))))
(assert (forall ((x tuple2)) (= x (unboxtuple2 (boxtuple2 x)))))
(assert (forall ((x tuple2)) (= (v14 x) (v1 x))))
(declare-fun len (Dcr Type Poly) Int)
(declare-fun index (Dcr Type Poly Poly) Poly)
(declare-fun view (Dcr Type Poly) Poly)
(declare-fun array_view (Dcr Type Dcr Type Poly) Poly)
(declare-fun index_of (Dcr Type Poly Poly) Int)
(declare-fun THREADS () Int)
(declare-fun wf (Poly Poly) Bool)
(declare-fun inv (Poly) Bool)
(assert (forall ((T Dcr) (T2 Type) (N Dcr) (N2 Type) (self Poly))
    (= (view v (ARRAY T T2 N N2) self) (array_view T T2 N N2 self))))
(declare-fun unchoose0 (Type Int Int Dcr Type Poly Poly Dcr Type Poly) Poly)
(assert (forall ((unhole0 Type)
      (unhole1 Int)
      (unhole2 Int)
      (unhole3 Dcr)
      (unhole4 Type)
      (unhole5 Poly)
      (unhole6 Poly)
      (unhole7 Dcr)
      (unhole8 Type)
      (unhole9 Poly))
    (exists ((i Poly))
      (and
        (< (unI i) unhole1)
        (=
          (unchoose0
            unhole0
            unhole1
            unhole2
            unhole3
            unhole4
            unhole5
            unhole6
            unhole7
            unhole8
            unhole9)
          i)))))
(assert (forall ((A Dcr) (A2 Type) (self Poly) (needle Poly))
    (=
      (index_of A A2 self needle)
      (unI (unchoose0 INT (len A A2 self) 0 A A2 self needle A A2 self)))))
(assert (forall ((self Poly))
    (=
      (inv self)
      (and
        (forall ((c Poly))
          (=
            (unboxState
              (v04 v USIZE (unboxOption (index v USIZE (boxv2 (current2 (unboxAbs self))) c))))
            (Running (unI (I (unI c))))))
        (forall ((t3 Poly))
          (=
            (unboxOption
              (index
                v
                USIZE
                (boxv2 (current2 (unboxAbs self)))
                (I (v05 (unboxState (index v State2 (boxv3 (states (unboxAbs self))) t3))))))
            (Some (I (unI t3)))))))))
(push)
(declare-const s Abs)
(assert (inv (boxAbs s)))
(check-sat)
(pop)
(declare-fun lemma_unlinked (Queue Queue v13 v13 Int) Bool)
(assert (forall ((old Queue) (new Queue) (a v13) (b v13) (i2 Int))
    (=
      (lemma_unlinked old new a b i2)
      (and
        (< i2 (len v USIZE (boxv (items (unboxQueue (boxQueue old))))))
        (forall ((x2 Poly))
          (=
            (prev (unboxThread (index v Thread2 (boxv4 b) x2)))
            (ite (not
                (unB
                  (v14
                    (unboxtuple2
                      (boxtuple2
                        (tuple22
                          (B true)
                          (B
                            (= (Add i2 1) (len v USIZE (boxv (items (unboxQueue (boxQueue old)))))))))))))
              (prev (unboxThread (boxv4 a)))
              (prev (unboxThread (index v Thread2 (boxv4 a) x2))))))))))
(declare-fun lemma_unlinked2 (Queue Queue v13 v13 Int) Bool)
(assert (forall ((old Queue) (new Queue) (a v13) (b v13) (i2 Int))
    (! (wf (boxQueue new) (boxv4 b)) :pattern ((lemma_unlinked2 old new a b i2)))))
(push)
(declare-const self0 Poly)
(declare-const ts0 Poly)
(declare-const t Int)
(declare-const verus_tmp_q v5)
(declare-const verus_tmp_ts0 v13)
(declare-const verus_tmp_i Int)
(declare-const tmp16 Queue)
(declare-const verus_tmp1 v5)
(declare-const q1 v5)
(declare-const verus_tmp11 v13)
(declare-const ts01 v13)
(declare-const verus_tmp21 Int)
(declare-const i1 Int)
(declare-const self3 Poly)
(assert (= verus_tmp1 (items (unboxQueue (v2 self0)))))
(assert (= verus_tmp_q verus_tmp1))
(assert (= q1 verus_tmp_q))
(assert (= verus_tmp11 (unboxv (view v (ARRAY v Thread2 v (CONST_INT 16)) (v2 ts0)))))
(assert (= verus_tmp_ts0 verus_tmp11))
(assert (= ts01 verus_tmp_ts0))
(assert (= verus_tmp21 (index_of v USIZE (boxv q1) (I t))))
(assert (= verus_tmp_i verus_tmp21))
(assert (= i1 verus_tmp_i))
(assert (< t THREADS))
(assert (=> (< (Add i1 1) (len v USIZE (boxv q1))) (= t 1)))
(assert (has_resolved v (MUTREF v Queue2) self3))
(assert (= tmp16 (unboxQueue (v2 self3))))
(assert (not
    (and
      (lemma_unlinked
        (unboxQueue (v2 self0))
        tmp16
        ts01
        (unboxv (view v (ARRAY v Thread2 v (CONST_INT 16)) (v2 ts0)))
        i1)
      (=> (lemma_unlinked2
          (unboxQueue self0)
          tmp16
          ts01
          (unboxv (view v (ARRAY v Thread2 v (CONST_INT 16)) (v2 ts0)))
          i1)
        (wf (v2 self3) (view v (ARRAY v Thread2 v (CONST_INT 16)) (v2 ts0)))))))
(check-sat)
(pop)
