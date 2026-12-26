(set-option :auto_config false)
(set-option :smt.mbqi false)
(set-option :smt.case_split 3)
(set-option :smt.qi.eager_threshold 100.0)
(set-option :smt.delay_units true)
(set-option :smt.arith.solver 2)
(set-option :smt.arith.nl false)
(set-option :pi.enabled false)
(set-option :rewriter.sort_disjunctions false)
(declare-sort unFunction 0)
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
(assert (forall ((m Poly) (d Dcr) (t2 Type))
    (!
      (has_type (v2 m) t2)
      :pattern
      ((MUTREF d t2) (v2 m))
      :qid
      prelude_mut_ref_current_has_type
      :skolemid
      skolem_prelude_mut_ref_current_has_type)))
(assert (forall ((x3 Bool))
    (!
      (= x3 (unB (B x3)))
      :pattern
      ((B x3))
      :qid
      prelude_unbox_box_bool
      :skolemid
      skolem_prelude_unbox_box_bool)))
(declare-fun Add (Int Int) Int)
(assert (forall ((x3 Int) (y Int))
    (! (= (Add x3 y) (+ x3 y)) :pattern ((Add x3 y)) :qid prelude_add :skolemid skolem_prelude_add)))
(declare-fun has_resolved (Dcr Type Poly) Bool)
(declare-sort v3 0)
(declare-sort Provenance 0)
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
(declare-sort v14 0)
(declare-sort v15 0)
(declare-sort v16 0)
(declare-sort v17 0)
(declare-sort v18 0)
(declare-datatypes
  ((ControlFlow 0)
    (Option 0)
    (PtrData 0)
    (Context 0)
    (Regs 0)
    (Pass 0)
    (Request 0)
    (Object 0)
    (Cap 0)
    (At 0)
    (Move 0)
    (State 0)
    (Thread 0)
    (Queue 0)
    (Endpoint 0)
    (Kernel 0)
    (Event 0)
    (MmuChange 0)
    (Effects 0)
    (Next 0)
    (Abs 0)
    (Fixed 0)
    (AbsEndpoint 0)
    (Entry 0)
    (Perms 0)
    (Mapping 0)
    (Range 0)
    (Place 0)
    (Space 0)
    (Home 0)
    (Spaces 0)
    (tuple0 0)
    (tuple1 0)
    (tuple2 0)
    (tuple3 0))
  (((Continue (v0 Poly)) (Break (v02 Poly)))
    ((None) (Some (v03 Poly)))
    ((PtrData2 (addr Int) (provenance Provenance) (metadata Poly)))
    ((Context2
        (x unFunction)
        (sp Int)
        (pc Int)
        (pstate Int)
        (tls Int)
        (fpcr Int)
        (fpsr Int)
        (v19 unFunction)))
    ((Regs2 (x2 v6) (sp2 Int) (pc2 Int) (pstate2 Int) (tls2 Int) (fpcr2 Int) (fpsr2 Int) (v20 v7)))
    ((Pass2 (slot Int) (send Bool) (receive Bool) (grant Bool) (whole Bool)))
    ((Send (slot2 Int) (msg Int) (wait Bool) (pass Option))
      (Receive (slot3 Int) (into Option))
      (Yield)
      (Call (slot4 Int) (msg2 Int) (reply_slot Int) (pass2 Option) (into2 Option))
      (Acknowledge (slot5 Int))
      (Map (target Option) (slot6 Int) (address Int) (write Bool) (live Bool) (exec Bool))
      (Unmap (target2 Option) (slot7 Int))
      (Drop (target3 Option) (slot8 Int))
      (Revoke (slot9 Int) (force Bool))
      (Signal (slot10 Int))
      (Give (thread Int) (pass3 Option) (into3 Option))
      (Take (thread2 Int) (slot11 Int) (into4 Option))
      (Start (thread3 Int) (pc3 Int) (argument Int) (priority Int))
      (Stop (thread4 Int))
      (Exit)
      (Split (slot12 Int) (at Int) (into5 Option))
      (Merge (slot13 Int) (other Int))
      (Furnish (thread5 Int) (slot14 Int))
      (Strip (thread6 Int) (slot15 Int))
      (Unknown))
    ((Endpoint2 (v04 Int)) (Memory (frame Int) (pages Int) (live2 Bool)) (Thread2 (v05 Int)))
    ((Cap2
        (object Object)
        (send2 Bool)
        (receive2 Bool)
        (grant2 Bool)
        (own Bool)
        (badge Int)
        (mapped Option)))
    ((Window (page Int) (code Bool)) (Tables (space Int)))
    ((Move2 (from Int) (to Int) (left Option) (new Cap)))
    ((Inactive)
      (Ready)
      (Running (v06 Int))
      (BlockedSending (endpoint Int) (badge2 Int) (pass4 Option) (reply Option) (into6 Option))
      (BlockedReceiving (endpoint2 Int) (into7 Option))
      (Faulted))
    ((Thread3
        (ctx Context)
        (state State)
        (space2 Int)
        (caps unFunction)
        (priority2 Int)
        (stopping Bool)
        (next Option)
        (prev Option)))
    ((Queue2 (head Option) (tail Option) (items v8)))
    ((Endpoint3 (waiting Queue) (receivers Bool) (device Bool) (pending Int)))
    ((Kernel2
        (threads unFunction)
        (ready unFunction)
        (endpoints unFunction)
        (current unFunction)
        (spaces Spaces)))
    ((SystemCall) (Fault) (TimeUp) (Interrupt (endpoint3 Int)) (Nothing))
    ((Nothing2) (Added (code2 Bool)) (Removed))
    ((Effects2 (stopped Option) (rearm Option) (mmu MmuChange) (kick Option) (room Bool)))
    ((Next2
        (space3 Option)
        (root Option)
        (changed Bool)
        (interrupt Option)
        (stopped2 Option)
        (rearm2 Option)
        (mmu2 MmuChange)
        (room2 Bool)
        (finished Bool)))
    ((Abs2
        (states v15)
        (regs v13)
        (spaces2 v8)
        (caps2 v12)
        (priorities v8)
        (stopping2 v4)
        (ready2 v11)
        (endpoints2 v14)
        (current2 v9)
        (maps v3)
        (homes v10)
        (fixed Fixed)))
    ((Fixed2 (kernel_lo Int) (kernel_hi Int)))
    ((AbsEndpoint2 (waiting2 v8) (receivers2 Bool) (device2 Bool) (pending2 Int)))
    ((Entry2 (core Int) (regs2 Regs) (event Event) (room3 Bool)))
    ((Perms2 (user Bool) (write2 Bool) (exec2 Bool) (device3 Bool)))
    ((Mapping2 (frame2 Int) (perms Perms) (level Int)))
    ((Range2 (start Int) (pages2 Int) (frame3 Int) (perms2 Perms)))
    ((Place2 (level2 Int) (prefix Int)))
    ((Space2 (pages3 Poly) (base Int) (used Int) (free Int) (places v17) (parents v18) (frees v5)))
    ((Home2 (frame4 Int) (pages4 Int)))
    ((Spaces2 (list unFunction) (kernel_lo2 Int) (kernel_hi2 Int)))
    ((tuple02))
    ((tuple12 (v07 Poly)))
    ((tuple22 (v08 Poly) (v1 Poly)))
    ((tuple32 (v09 Poly) (v110 Poly) (v22 Poly)))))
(declare-fun v010 (Dcr Type Option) Poly)
(declare-fun v011 (State) Int)
(declare-fun prev2 (Thread) Option)
(declare-fun items2 (Queue) v8)
(declare-fun states2 (Abs) v15)
(declare-fun current3 (Abs) v9)
(declare-fun v111 (tuple2) Poly)
(declare-fun Option2 (Dcr Type) Type)
(declare-fun Seq (Dcr Type) Type)
(declare-const State2 Type)
(declare-const Thread4 Type)
(declare-const Queue3 Type)
(declare-fun boxv (v8) Poly)
(declare-fun boxv2 (v9) Poly)
(declare-fun boxv3 (v15) Poly)
(declare-fun boxv4 (v16) Poly)
(declare-fun unboxv (Poly) v16)
(declare-fun unboxOption (Poly) Option)
(declare-fun unboxState (Poly) State)
(declare-fun unboxThread (Poly) Thread)
(declare-fun boxQueue (Queue) Poly)
(declare-fun unboxQueue (Poly) Queue)
(declare-fun boxAbs (Abs) Poly)
(declare-fun unboxAbs (Poly) Abs)
(declare-fun boxtuple2 (tuple2) Poly)
(declare-fun unboxtuple2 (Poly) tuple2)
(assert (forall ((x3 Poly))
    (!
      (= x3 (boxv4 (unboxv x3)))
      :pattern
      ((has_type x3 (Seq v Thread4)))
      :qid
      internal_vstd__seq__Seq<lib!t__ipc.t__Thread.>_unbox_axiom_definition
      :skolemid
      skolem_internal_vstd__seq__Seq<lib!t__ipc.t__Thread.>_unbox_axiom_definition)))
(assert (forall ((x3 Poly))
    (!
      (= x3 (boxQueue (unboxQueue x3)))
      :pattern
      ((has_type x3 Queue3))
      :qid
      internal_lib__ipc__Queue_unbox_axiom_definition
      :skolemid
      skolem_internal_lib__ipc__Queue_unbox_axiom_definition)))
(assert (forall ((x3 tuple2))
    (!
      (= x3 (unboxtuple2 (boxtuple2 x3)))
      :pattern
      ((boxtuple2 x3))
      :qid
      internal_crate__tuple__2_box_axiom_definition
      :skolemid
      skolem_internal_crate__tuple__2_box_axiom_definition)))
(assert (forall ((x3 tuple2))
    (!
      (= (v111 x3) (v1 x3))
      :pattern
      ((v111 x3))
      :qid
      internal_t__tuple__2./tuple__2/1_accessor_definition
      :skolemid
      skolem_internal_t__tuple__2./tuple__2/1_accessor_definition)))
(declare-fun len (Dcr Type Poly) Int)
(declare-fun index (Dcr Type Poly Poly) Poly)
(declare-fun view (Dcr Type Poly) Poly)
(declare-fun array_view (Dcr Type Dcr Type Poly) Poly)
(declare-fun index_of (Dcr Type Poly Poly) Int)
(declare-fun THREADS () Int)
(declare-fun wf (Poly Poly) Bool)
(declare-fun inv (Poly) Bool)
(assert (forall ((T Dcr) (T2 Type) (N Dcr) (N2 Type) (a Poly))
    (!
      (has_type (array_view T T2 N N2 a) (Seq T T2))
      :pattern
      ((array_view T T2 N N2 a))
      :qid
      internal_vstd!t__array.array_view.?_pre_post_definition
      :skolemid
      skolem_internal_vstd!t__array.array_view.?_pre_post_definition)))
(assert (forall ((T Dcr) (T2 Type) (N Dcr) (N2 Type) (self Poly))
    (!
      (= (view v (ARRAY T T2 N N2) self) (array_view T T2 N N2 self))
      :pattern
      ((view v (ARRAY T T2 N N2) self))
      :qid
      internal_vstd!t__array.impl&__0.view.?_definition
      :skolemid
      skolem_internal_vstd!t__array.impl&__0.view.?_definition)))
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
    (!
      (exists ((i Poly))
        (and
          (let ((tmp%%$1 (unI i))) (let ((tmp%%$2 unhole1)) (< tmp%%$1 tmp%%$2)))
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
            i)))
      :pattern
      ((unchoose0 unhole0 unhole1 unhole2 unhole3 unhole4 unhole5 unhole6 unhole7 unhole8 unhole9)))))
(assert (forall ((A Dcr) (A2 Type) (self Poly) (needle Poly))
    (!
      (=
        (index_of A A2 self needle)
        (unI (unchoose0 INT (len A A2 self) 0 A A2 self needle A A2 self)))
      :pattern
      ((index_of A A2 self needle))
      :qid
      internal_vstd!t__seq_lib.impl&__0.index_of.?_definition
      :skolemid
      skolem_internal_vstd!t__seq_lib.impl&__0.index_of.?_definition)))
(assert (forall ((self Poly))
    (!
      (=
        (inv self)
        (and
          (forall ((c Poly))
            (!
              (=
                (unboxState
                  (index
                    v
                    State2
                    (boxv3 (states2 (unboxAbs self)))
                    (v010
                      v
                      USIZE
                      (unboxOption (index v USIZE (boxv2 (current3 (unboxAbs self))) c)))))
                (Running (unI (I (unI c)))))
              :pattern
              ((index v (Option2 v USIZE) (boxv2 (current3 (unboxAbs self))) c))
              :qid
              user_lib__ipc__Abs__inv_11
              :skolemid
              skolem_user_lib__ipc__Abs__inv_11))
          (forall ((t3 Poly))
            (!
              (=
                (unboxOption
                  (index
                    v
                    (Option2 v USIZE)
                    (boxv2 (current3 (unboxAbs self)))
                    (I (v011 (unboxState (index v State2 (boxv3 (states2 (unboxAbs self))) t3))))))
                (Some (I (unI t3))))
              :pattern
              ((index v State2 (boxv3 (states2 (unboxAbs self))) t3))
              :qid
              user_lib__ipc__Abs__inv_12
              :skolemid
              skolem_user_lib__ipc__Abs__inv_12))))
      :pattern
      ((inv self))
      :qid
      internal_lib!t__ipc.impl&__29.inv.?_definition
      :skolemid
      skolem_internal_lib!t__ipc.impl&__29.inv.?_definition)))
(push)
(declare-const s Abs)
(assert (inv (boxAbs s)))
(check-sat)
(pop)
(declare-fun lemma_unlinked (Queue Queue v16 v16 Int) Bool)
(assert (forall ((old Queue) (new2 Queue) (a v16) (b v16) (i2 Int))
    (!
      (=
        (lemma_unlinked old new2 a b i2)
        (and
          (let ((tmp%%$1 i2))
            (let ((tmp%%$2 (len v USIZE (boxv (items2 (unboxQueue (boxQueue old)))))))
              (< tmp%%$1 tmp%%$2)))
          (let ((q$ (items2 (unboxQueue (boxQueue old)))))
            (let ((tmp%%$ (tuple22 (B true) (B (= (Add i2 1) (len v USIZE (boxv q$)))))))
              (let ((last$ (unB (v111 (unboxtuple2 (boxtuple2 tmp%%$))))))
                (forall ((x4 Poly))
                  (=
                    (prev2 (unboxThread (index v Thread4 (boxv4 b) x4)))
                    (ite (not last$)
                      (prev2 (unboxThread (boxv4 a)))
                      (prev2 (unboxThread (index v Thread4 (boxv4 a) x4)))))))))))
      :pattern
      ((lemma_unlinked old new2 a b i2))
      :qid
      internal_req__lib!t__ipc.lemma_unlinked._definition
      :skolemid
      skolem_internal_req__lib!t__ipc.lemma_unlinked._definition)))
(declare-fun lemma_unlinked2 (Queue Queue v16 v16 Int) Bool)
(assert (forall ((old Queue) (new2 Queue) (a v16) (b v16) (i2 Int))
    (!
      (wf (boxQueue new2) (boxv4 b))
      :pattern
      ((lemma_unlinked2 old new2 a b i2))
      :qid
      internal_ens__lib!t__ipc.lemma_unlinked._definition
      :skolemid
      skolem_internal_ens__lib!t__ipc.lemma_unlinked._definition)))
(push)
(declare-const self0 Poly)
(declare-const ts0 Poly)
(declare-const t Int)
(declare-const verus_tmp_q v8)
(declare-const verus_tmp_ts0 v16)
(declare-const verus_tmp_i Int)
(declare-const tmp15 Queue)
(declare-const tmp16 Queue)
(declare-const tmp17 v16)
(declare-const verus_tmp1 v8)
(declare-const q1 v8)
(declare-const verus_tmp11 v16)
(declare-const ts01 v16)
(declare-const verus_tmp21 Int)
(declare-const i1 Int)
(declare-const ts1 Poly)
(declare-const ts2 Poly)
(declare-const ts3 Poly)
(declare-const self3 Poly)
(assert (not
    (=> (= verus_tmp1 (items2 (unboxQueue (v2 self0))))
      (=> (= verus_tmp_q verus_tmp1)
        (=> (= q1 verus_tmp_q)
          (=> (= verus_tmp11 (unboxv (view v (ARRAY v Thread4 v (CONST_INT 16)) (v2 ts0))))
            (=> (= verus_tmp_ts0 verus_tmp11)
              (=> (= ts01 verus_tmp_ts0)
                (=> (= verus_tmp21 (index_of v USIZE (boxv q1) (I t)))
                  (=> (= verus_tmp_i verus_tmp21)
                    (=> (= i1 verus_tmp_i)
                      (=> (and (< t THREADS) (=> (< (Add i1 1) (len v USIZE (boxv q1))) (= true t)))
                        (or
                          (=> (= ts1 ts0) false)
                          (=> (= ts2 ts1)
                            (=> (= ts3 ts2)
                              (=> (has_resolved v (MUTREF v Queue3) self3)
                                (=> (= tmp15 (unboxQueue (v2 self0)))
                                  (=> (= tmp16 (unboxQueue (v2 self3)))
                                    (=> (=
                                        tmp17
                                        (unboxv
                                          (view v (ARRAY v Thread4 v (CONST_INT 16)) (v2 ts3))))
                                      (and
                                        (lemma_unlinked tmp15 tmp16 ts01 tmp17 i1)
                                        (=> (lemma_unlinked2 tmp15 tmp16 ts01 tmp17 i1)
                                          (wf
                                            (v2 self3)
                                            (view v (ARRAY v Thread4 v (CONST_INT 16)) (v2 ts3))))))))))))))))))))))))
(check-sat)
(pop)
