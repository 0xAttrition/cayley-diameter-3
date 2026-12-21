import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic.Group

/-! Kernel-checked certificates for Cayley graphs of permutation groups with diameter 3. -/

namespace DD
open Equiv

/-- The (right) Cayley graph: `g ~ h` iff `g⁻¹ * h ∈ S`. -/
def cay {G : Type*} [Group G] (S : Finset G) (h1 : 1 ∉ S) (hi : ∀ s ∈ S, s⁻¹ ∈ S) : SimpleGraph G where
  Adj g h := g⁻¹ * h ∈ S
  symm := ⟨fun g h hs => by simpa using hi _ hs⟩
  loopless := ⟨fun g hg => h1 (by simpa using hg)⟩

/-- `HasCayley d k n`: some group of order `n` has a `d`-regular Cayley graph of diameter exactly `k`. -/
def HasCayley (d k n : ℕ) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G) (S : Finset G) (h1 : 1 ∉ S) (hi : ∀ s ∈ S, s⁻¹ ∈ S),
    Fintype.card G = n ∧ (∀ g, ((cay S h1 hi).neighborSet g).ncard = d) ∧
    (cay S h1 hi).Connected ∧ (cay S h1 hi).diam = k

def force (N : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (f 0) (fun k _ => f (k + 1)) N
theorem force_eq (N f) : force N f = f N := by cases N <;> rfl
def allB (f : ℕ → Bool) (n : ℕ) : Bool := Nat.rec true (fun k ih => f k && ih) n
theorem allB_iff (f n) : allB f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allB]
  | succ n ih =>
    have : allB f (n + 1) = (f n && allB f n) := rfl
    rw [this, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, h'⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h2 | rfl
      · exact h' i h2
      · exact h
    · exact fun h => ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

/-- digit `p` (6 bits) of the packed permutation `N` -/
def get (N p : ℕ) : ℕ := Nat.land (Nat.shiftRight N (Nat.mul 6 p)) 63

structure Cert where
  m : ℕ          -- points
  d : ℕ          -- generators
  n : ℕ          -- group order
  gens : ℕ       -- packed: d+1 permutations, the last one the identity
  inv : ℕ        -- packed 6-bit: index of the inverse generator
  V : ℕ          -- packed: all n elements, sorted by key
  W : ℕ          -- packed 18-bit: word (a,b,c)
  X : ℕ          -- packed 12-bit: index of V[i]*S[s] at position i*d+s
  one : ℕ        -- index of the identity
  b0 : ℕ
  b1 : ℕ
  b2 : ℕ
  b3 : ℕ

variable (c : Cert)
def Cert.blk (A i : ℕ) : ℕ := Nat.land (Nat.shiftRight A (Nat.mul (Nat.mul 6 c.m) i)) (Nat.sub (Nat.pow 2 (Nat.mul 6 c.m)) 1)
def Cert.g (a : ℕ) : ℕ := c.blk c.gens a
def Cert.v (i : ℕ) : ℕ := c.blk c.V i
def Cert.wa (i : ℕ) : ℕ := get c.W (3 * i)
def Cert.wb (i : ℕ) : ℕ := get c.W (3 * i + 1)
def Cert.wc (i : ℕ) : ℕ := get c.W (3 * i + 2)
def Cert.nx (i s : ℕ) : ℕ := Nat.land (Nat.shiftRight c.X (Nat.mul 12 (Nat.add (Nat.mul i c.d) s))) 4095
def Cert.key (N : ℕ) : ℕ := ((get N c.b0 * 64 + get N c.b1) * 64 + get N c.b2) * 64 + get N c.b3

def Cert.okGens : Bool :=
  allB (fun a => force (c.g a) fun A => force (c.g (get c.inv a)) fun B =>
    Nat.blt (get c.inv a) c.d &&
    allB (fun p => Nat.blt (get A p) c.m && Nat.beq (get A (get B p)) p && Nat.beq (get B (get A p)) p) c.m) c.d
  && force (c.g c.d) (fun A => allB (fun p => Nat.beq (get A p) p) c.m)
  && force (c.v c.one) (fun A => allB (fun p => Nat.beq (get A p) p) c.m)
  && Nat.blt c.one c.n && Nat.blt c.b0 c.m && Nat.blt c.b1 c.m && Nat.blt c.b2 c.m && Nat.blt c.b3 c.m
  && Nat.blt ((c.d + 1) * (c.d + 1)) c.n
/-- generators are distinct and not the identity -/
def Cert.okDist : Bool :=
  allB (fun a => allB (fun b => !(allB (fun p => Nat.beq (get (c.g a) p) (get (c.g b) p)) c.m)) a) (c.d + 1)
def Cert.okRow (i : ℕ) : Bool :=
  force (c.v i) fun N => force (c.g (c.wa i)) fun A => force (c.g (c.wb i)) fun B => force (c.g (c.wc i)) fun C =>
    Nat.ble (c.wa i) c.d && Nat.ble (c.wb i) c.d && Nat.ble (c.wc i) c.d &&
    allB (fun p => Nat.beq (get N p) (get A (get B (get C p)))) c.m &&
    allB (fun s => force (c.nx i s) fun j => Nat.blt j c.n && force (c.v j) fun M => force (c.g s) fun T =>
      allB (fun p => Nat.beq (get M p) (get N (get T p))) c.m) c.d
def Cert.okKey : Bool := allB (fun i => Nat.blt (c.key (c.v i)) (c.key (c.v (i + 1)))) (c.n - 1)

section sound
variable {c}
variable (hG : c.okGens = true) (hD : c.okDist = true) (hR : ∀ i < c.n, c.okRow i = true) (hK : c.okKey = true)

theorem nb (a b : ℕ) : Nat.beq a b = true ↔ a = b := by simp [Nat.beq_eq]
theorem nl (a b : ℕ) : Nat.blt a b = true ↔ a < b := by simp [Nat.blt]
theorem nle (a b : ℕ) : Nat.ble a b = true ↔ a ≤ b := by simp

include hG in
theorem gens_spec : (∀ a < c.d, get c.inv a < c.d ∧ ∀ p < c.m, get (c.g a) p < c.m ∧
      get (c.g a) (get (c.g (get c.inv a)) p) = p ∧ get (c.g (get c.inv a)) (get (c.g a) p) = p) ∧
    (∀ p < c.m, get (c.g c.d) p = p) ∧ (∀ p < c.m, get (c.v c.one) p = p) ∧ c.one < c.n ∧
    c.b0 < c.m ∧ c.b1 < c.m ∧ c.b2 < c.m ∧ c.b3 < c.m ∧ (c.d + 1) * (c.d + 1) < c.n := by
  simp only [Cert.okGens, force_eq, Bool.and_eq_true, allB_iff, nb, nl] at hG
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hG
  exact ⟨fun a ha => ⟨(h1 a ha).1, fun p hp => ⟨((h1 a ha).2 p hp).1.1, ((h1 a ha).2 p hp).1.2, ((h1 a ha).2 p hp).2⟩⟩,
    h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- generator `a` as a genuine permutation -/
def gen (a : Fin c.d) : Perm (Fin c.m) where
  toFun p := ⟨get (c.g a) p, (((gens_spec hG).1 a a.2).2 p p.2).1⟩
  invFun p := ⟨get (c.g (get c.inv a)) p, (((gens_spec hG).1 _ ((gens_spec hG).1 a a.2).1).2 p p.2).1⟩
  left_inv p := Fin.ext (((gens_spec hG).1 a a.2).2 p p.2).2.2
  right_inv p := Fin.ext (((gens_spec hG).1 a a.2).2 p p.2).2.1

def S : Finset (Perm (Fin c.m)) := Finset.univ.image (gen hG)

include hD in
theorem dist_spec : ∀ a < c.d + 1, ∀ b < a, ∃ p < c.m, get (c.g a) p ≠ get (c.g b) p := by
  intro a ha b hb
  simp only [Cert.okDist, allB_iff] at hD
  have := hD a ha b hb
  rw [Bool.not_eq_true', ← Bool.not_eq_true, allB_iff] at this
  push Not at this
  obtain ⟨p, hp, h⟩ := this
  exact ⟨p, hp, fun h' => h ((nb _ _).2 h')⟩

include hD in
theorem gen_inj : Function.Injective (gen hG) := by
  have key : ∀ a b : Fin c.d, b.1 < a.1 → gen hG a ≠ gen hG b := by
    intro a b hab h
    obtain ⟨p, hp, hne⟩ := dist_spec hD a (by omega) b hab
    exact hne (congrArg Fin.val (DFunLike.congr_fun h (⟨p, hp⟩ : Fin c.m)))
  intro a b h
  rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
  · exact absurd h.symm (key b a h1)
  · exact Fin.ext h1
  · exact absurd h (key a b h1)

include hD in
theorem card_S : (S hG).card = c.d := by
  rw [S, Finset.card_image_of_injective _ (gen_inj hG hD)]; simp

include hD in
theorem one_notMem : 1 ∉ S hG := by
  intro h
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
  obtain ⟨p, hp, hne⟩ := dist_spec hD c.d (by omega) a a.2
  apply hne
  rw [(gens_spec hG).2.1 p hp]
  exact (congrArg Fin.val (DFunLike.congr_fun ha (⟨p, hp⟩ : Fin c.m))).symm

theorem inv_mem : ∀ s ∈ S hG, s⁻¹ ∈ S hG := by
  intro s h
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h
  refine Finset.mem_image.2 ⟨⟨get c.inv a, ((gens_spec hG).1 a a.2).1⟩, Finset.mem_univ _, ?_⟩
  ext p; rfl

/-- letter: generator, or the identity for index `d` -/
def let' (a : ℕ) : Perm (Fin c.m) := if h : a < c.d then gen hG ⟨a, h⟩ else 1

theorem let_apply {a : ℕ} (ha : a ≤ c.d) (p : Fin c.m) : ((let' hG a p : Fin c.m) : ℕ) = get (c.g a) p := by
  unfold let'
  split
  · rfl
  · have : a = c.d := by omega
    subst this; simpa using ((gens_spec hG).2.1 p p.2).symm

theorem let_mem (a : ℕ) : let' hG a ∈ insert 1 (S hG) := by
  unfold let'; split
  · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · exact Finset.mem_insert_self _ _

def el (i : ℕ) : Perm (Fin c.m) := let' hG (c.wa i) * let' hG (c.wb i) * let' hG (c.wc i)

include hR in
theorem row_spec {i : ℕ} (hi : i < c.n) : (∀ p : Fin c.m, ((el hG i p : Fin c.m) : ℕ) = get (c.v i) p) ∧
    ∀ s < c.d, c.nx i s < c.n ∧ ∀ p < c.m, get (c.v (c.nx i s)) p = get (c.v i) (get (c.g s) p) := by
  have h := hR i hi
  simp only [Cert.okRow, force_eq, Bool.and_eq_true, allB_iff, nb, nl, nle] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨fun p => ?_, h5⟩
  rw [h4 p p.2, el, Perm.mul_apply, Perm.mul_apply, let_apply hG h1, let_apply hG h2, let_apply hG h3]

include hR in
theorem el_mul {i : ℕ} (hi : i < c.n) (a : Fin c.d) : el hG (c.nx i a) = el hG i * gen hG a := by
  obtain ⟨h1, h2⟩ := row_spec hG hR hi
  ext p
  rw [(row_spec hG hR (h2 a a.2).1).1 p, (h2 a a.2).2 p p.2, Perm.mul_apply, h1]
  rfl

theorem el_mem (i : ℕ) : el hG i ∈ Subgroup.closure (S hG : Set (Perm (Fin c.m))) := by
  have : ∀ a, let' hG a ∈ Subgroup.closure (S hG : Set (Perm (Fin c.m))) := fun a => by
    rcases Finset.mem_insert.1 (let_mem hG a) with h | h
    · rw [h]; exact one_mem _
    · exact Subgroup.subset_closure h
  exact mul_mem (mul_mem (this _) (this _)) (this _)

include hR in
theorem exists_el {g} (hg : g ∈ Subgroup.closure (S hG : Set (Perm (Fin c.m)))) : ∃ i < c.n, el hG i = g := by
  have gs := gens_spec hG
  have base : ∃ i < c.n, el hG i = 1 := ⟨c.one, gs.2.2.2.1, by
    ext p; rw [(row_spec hG hR gs.2.2.2.1).1 p, gs.2.2.1 p p.2]; rfl⟩
  have step : ∀ x, ∀ y ∈ S hG, (∃ i < c.n, el hG i = x) → ∃ i < c.n, el hG i = x * y := by
    rintro x y hy ⟨i, hi, rfl⟩
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨_, ((row_spec hG hR hi).2 a a.2).1, el_mul hG hR hi a⟩
  induction hg using Subgroup.closure_induction_right with
  | one => exact base
  | mul_right x _ y hy ih => exact step x y hy ih
  | mul_inv_cancel x _ y hy ih => exact step x _ (inv_mem hG y hy) ih

include hR hK in
theorem el_inj {i j : ℕ} (hi : i < c.n) (hj : j < c.n) (h : el hG i = el hG j) : i = j := by
  simp only [Cert.okKey, allB_iff, nl] at hK
  have mono : ∀ b, b < c.n → ∀ a < b, c.key (c.v a) < c.key (c.v b) := by
    intro b
    induction b with
    | zero => intro _ a ha; omega
    | succ b ih =>
      intro hb a ha
      have h1 := hK b (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h2 | rfl
      · exact (ih (by omega) a h2).trans h1
      · exact h1
  have gs := gens_spec hG
  have hk : c.key (c.v i) = c.key (c.v j) := by
    have e : ∀ q < c.m, get (c.v i) q = get (c.v j) q := fun q hq => by
      rw [← (row_spec hG hR hi).1 ⟨q, hq⟩, ← (row_spec hG hR hj).1 ⟨q, hq⟩, h]
    unfold Cert.key
    rw [e _ gs.2.2.2.2.1, e _ gs.2.2.2.2.2.1, e _ gs.2.2.2.2.2.2.1, e _ gs.2.2.2.2.2.2.2.1]
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd hk (mono j hj i h1).ne
  · exact h1
  · exact absurd hk.symm (mono i hi j h1).ne

abbrev Gp := Subgroup.closure (S hG : Set (Perm (Fin c.m)))

include hR hK in
theorem card_Gp : Nat.card (Gp hG) = c.n := by
  have : Function.Bijective (fun i : Fin c.n => (⟨el hG i, el_mem hG i⟩ : Gp hG)) :=
    ⟨fun i j h => Fin.ext (el_inj hG hR hK i.2 j.2 (congrArg Subtype.val h)),
     fun g => by obtain ⟨i, hi, h⟩ := exists_el hG hR g.2; exact ⟨⟨i, hi⟩, Subtype.ext h⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ this)]; simp

end sound

/-- Abstract step: a short-word cover gives diameter exactly 3. -/
theorem hasCayley_of {G : Type} [Group G] [Fintype G] {d n : ℕ} (S : Finset G) (h1 : 1 ∉ S)
    (hi : ∀ s ∈ S, s⁻¹ ∈ S) (hc : Fintype.card G = n) (hd : S.card = d) (hn : (d + 1) * (d + 1) < n)
    (cov : ∀ g : G, ∃ x y z, (x = 1 ∨ x ∈ S) ∧ (y = 1 ∨ y ∈ S) ∧ (z = 1 ∨ z ∈ S) ∧ x * y * z = g) :
    HasCayley d 3 n := by
  classical
  refine ⟨G, inferInstance, inferInstance, S, h1, hi, hc, ?_, ?_⟩
  · intro g
    have : (cay S h1 hi).neighborSet g = ((S.image (g * ·) : Finset G) : Set G) := by
      ext h
      simp only [SimpleGraph.mem_neighborSet, cay, Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨fun hs => ⟨_, hs, by group⟩, by rintro ⟨s, hs, rfl⟩; simpa using hs⟩
    rw [this, Set.ncard_coe_finset, Finset.card_image_of_injective _ (mul_right_injective g), hd]
  set Γ := cay S h1 hi with hΓ
  have stp : ∀ (g x : G), (x = 1 ∨ x ∈ S) → ∃ p : Γ.Walk g (g * x), p.length ≤ 1 := by
    rintro g x (rfl | hx)
    · exact ⟨SimpleGraph.Walk.nil.copy rfl (mul_one g).symm, by simp⟩
    · have : Γ.Adj g (g * x) := by show g⁻¹ * (g * x) ∈ S; simpa using hx
      exact ⟨this.toWalk, by simp⟩
  have wk : ∀ g h : G, ∃ p : Γ.Walk g h, p.length ≤ 3 := by
    intro g h
    obtain ⟨x, y, z, hx, hy, hz, e⟩ := cov (g⁻¹ * h)
    obtain ⟨p, hp⟩ := stp g x hx
    obtain ⟨q, hq⟩ := stp (g * x) y hy
    obtain ⟨r, hr⟩ := stp (g * x * y) z hz
    have eh : g * x * y * z = h := by rw [mul_assoc g, mul_assoc g, e]; group
    exact ⟨((p.append q).append r).copy rfl eh, by simp; omega⟩
  haveI : Nonempty G := ⟨1⟩
  have conn : Γ.Connected := ⟨fun g h => ⟨(wk g h).choose⟩⟩
  refine ⟨conn, le_antisymm ?_ ?_⟩
  · obtain ⟨g, h, e⟩ := Γ.exists_dist_eq_diam
    obtain ⟨p, hp⟩ := wk g h
    rw [← e]; exact (SimpleGraph.dist_le p).trans hp
  · by_contra hlt
    have hle : Γ.diam ≤ 2 := by omega
    have fin : Γ.ediam ≠ ⊤ := by
      exact SimpleGraph.connected_iff_ediam_ne_top.1 conn
    have two : ∀ g : G, g ∈ ((insert 1 S) ×ˢ (insert 1 S)).image (fun q : G × G => q.1 * q.2) := by
      intro g
      obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist 1 g
      have hl : p.length ≤ 2 := hp ▸ (SimpleGraph.dist_le_diam fin).trans hle
      rw [Finset.mem_image]
      match p, hl with
      | .nil, _ => exact ⟨(1, 1), by simp, by simp⟩
      | .cons a .nil, _ =>
        have a' : (1 : G)⁻¹ * g ∈ S := a
        exact ⟨(1, g), by simp at a'; simp [a'], by simp⟩
      | .cons (v := v) a (.cons b .nil), _ =>
        have a' : (1 : G)⁻¹ * v ∈ S := a
        have b' : v⁻¹ * g ∈ S := b
        exact ⟨(v, v⁻¹ * g), by simp at a'; simp [a', b'], by simp⟩
      | .cons _ (.cons _ (.cons _ _)), h => simp at h
    have c1 : Fintype.card G ≤ (d + 1) * (d + 1) := by
      rw [← Finset.card_univ, ← Finset.eq_univ_of_forall two]
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_insert_of_notMem h1, hd]
    omega

theorem Cert.sound (hG : c.okGens = true) (hD : c.okDist = true) (hR : ∀ i < c.n, c.okRow i = true)
    (hK : c.okKey = true) : HasCayley c.d 3 c.n := by
  classical
  have : Fintype (Gp hG) := Fintype.ofFinite _
  let T : Finset (Gp hG) := (S hG).attach.image fun s => ⟨s.1, Subgroup.subset_closure s.2⟩
  have mT : ∀ x : Gp hG, x ∈ T ↔ x.1 ∈ S hG := by
    intro x; simp only [T, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun h => ⟨x.1, h, rfl⟩⟩
  refine hasCayley_of T (fun h => one_notMem hG hD ((mT 1).1 h))
    (fun s hs => (mT _).2 (inv_mem hG _ ((mT s).1 hs))) ?_ ?_ (gens_spec hG).2.2.2.2.2.2.2.2 ?_
  · rw [← Nat.card_eq_fintype_card, card_Gp hG hR hK]
  · have inj : Function.Injective (fun s : {x // x ∈ S hG} => (⟨s.1, Subgroup.subset_closure s.2⟩ : Gp hG)) :=
      fun a b h => Subtype.ext (congrArg (fun z : Gp hG => z.1) h)
    rw [show T.card = _ from Finset.card_image_of_injective _ inj, Finset.card_attach, card_S hG hD]
  · intro g
    obtain ⟨i, hi, e⟩ := exists_el hG hR g.2
    have L : ∀ a, ∃ x : Gp hG, x.1 = let' hG a ∧ (x = 1 ∨ x ∈ T) := by
      intro a
      rcases Finset.mem_insert.1 (let_mem hG a) with h | h
      · exact ⟨1, h.symm, .inl rfl⟩
      · exact ⟨⟨_, Subgroup.subset_closure h⟩, rfl, .inr ((mT _).2 h)⟩
    obtain ⟨x, hx, hx'⟩ := L (c.wa i)
    obtain ⟨y, hy, hy'⟩ := L (c.wb i)
    obtain ⟨z, hz, hz'⟩ := L (c.wc i)
    exact ⟨x, y, z, hx', hy', hz', Subtype.ext (by rw [← e]; simp [el, hx, hy, hz])⟩

end DD
