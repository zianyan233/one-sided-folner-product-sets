module

public import Mathlib.GroupTheory.CosetCover
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Tactic.Group

/-!
The one-sided product-set question. All density tests below use natural numbers.
The published two-sided theorem is passed as an explicit argument.
-/

@[expose] public section

open scoped Pointwise
open Finset
noncomputable section

namespace OneSided
variable {G : Type*} [Group G]

def Rectangle (A : Set G) : Prop :=
  ∃ B C : Set G, B.Infinite ∧ C.Infinite ∧ ∀ b ∈ B, ∀ c ∈ C, b * c ∈ A

/-- The FC-centre. -/
def fc (G : Type*) [Group G] : Subgroup G where
  carrier := {x | (conjugatesOf x).Finite}
  one_mem' := by
    apply (Set.finite_singleton (1 : G)).subset
    intro y hy
    obtain ⟨t, rfl⟩ := isConj_iff.mp (show IsConj 1 y from hy)
    simp
  mul_mem' := by
    intro x y hx hy
    change (conjugatesOf x).Finite at hx
    change (conjugatesOf y).Finite at hy
    apply (hx.image2 (· * ·) hy).subset
    intro z hz
    obtain ⟨t, rfl⟩ := isConj_iff.mp (show IsConj (x * y) z from hz)
    exact ⟨_, isConj_iff.mpr ⟨t, rfl⟩, _, isConj_iff.mpr ⟨t, rfl⟩, by group⟩
  inv_mem' := by
    intro x hx
    change (conjugatesOf x).Finite at hx
    apply (hx.image (·⁻¹)).subset
    intro y hy
    obtain ⟨t, rfl⟩ := isConj_iff.mp (show IsConj x⁻¹ y from hy)
    exact ⟨_, isConj_iff.mpr ⟨t, rfl⟩, by group⟩

theorem small_centralizer {d : G} (hd : d ∉ fc G) :
    ¬ (Subgroup.centralizer ({d} : Set G)).FiniteIndex := by
  intro hi
  let : (Subgroup.centralizer ({d} : Set G)).FiniteIndex := hi
  obtain ⟨R, hR, _⟩ := (Subgroup.centralizer ({d} : Set G)).exists_isComplement_left 1
  apply hd
  change (conjugatesOf d).Finite
  apply (hR.finite_left.image (fun a : G => a * d * a⁻¹)).subset
  intro y hy
  obtain ⟨t, rfl⟩ := isConj_iff.mp (show IsConj d y from hy)
  let a : G := hR.toLeftFun t
  have hc : a⁻¹ * t * d = d * (a⁻¹ * t) :=
    Subgroup.mem_centralizer_singleton_iff.mp (hR.inv_toLeftFun_mul_mem t)
  refine ⟨a, (hR.toLeftFun t).property, ?_⟩
  calc
    a * d * a⁻¹ = a * (d * (a⁻¹ * t)) * t⁻¹ := by group
    _ = a * (a⁻¹ * t * d) * t⁻¹ := by rw [hc]
    _ = t * d * t⁻¹ := by group

/-- A finite family of forbidden equations, each confined to one coset. -/
theorem avoid {ι : Type*} [Finite ι] (bad : ι → G → Prop)
    (h : ∀ i, ∃ (H : Subgroup G) (a : G), ¬ H.FiniteIndex ∧
      ∀ t, bad i t → a⁻¹ * t ∈ H) :
    ∃ t, ∀ i, ¬ bad i t := by
  classical
  let := Fintype.ofFinite ι
  choose H a hi ha using h
  by_contra! he
  have cover : ⋃ i ∈ (univ : Finset ι), a i • (H i : Set G) = Set.univ := by
    refine Set.eq_univ_of_forall fun t => ?_
    obtain ⟨i, hit⟩ := he t
    exact Set.mem_iUnion₂.mpr ⟨i, mem_univ _, (mem_leftCoset_iff _).mpr (ha i t hit)⟩
  obtain ⟨i, _, hfi⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover cover
  exact hi i hfi

/-- Avoid a finite collection of FC-cosets, and prevent specified right
differences inside a translate. -/
theorem place (hi : ¬ (fc G).FiniteIndex) (F P D : Finset G) :
    ∃ t : G, (∀ f ∈ F, ∀ p ∈ P, p⁻¹ * (f * t) ∉ fc G) ∧
      ∀ d ∈ D, d ∉ fc G → ∀ f ∈ F, ∀ g ∈ F, f * t * d ≠ g * t := by
  classical
  let I := (↥F × ↥P) ⊕ (↥D × ↥F × ↥F)
  let bad : I → G → Prop := Sum.elim
    (fun i t => i.2.val⁻¹ * (i.1.val * t) ∈ fc G)
    (fun i t => i.1.val ∉ fc G ∧ i.2.1.val * t * i.1.val = i.2.2.val * t)
  have h : ∀ i, ∃ (H : Subgroup G) (a : G), ¬ H.FiniteIndex ∧
      ∀ t, bad i t → a⁻¹ * t ∈ H := by
    rintro (⟨⟨f, _⟩, ⟨p, _⟩⟩ | ⟨⟨d, _⟩, ⟨f, _⟩, ⟨g, _⟩⟩)
    · refine ⟨fc G, f⁻¹ * p, hi, fun t ht => ?_⟩
      rw [mul_inv_rev, inv_inv, mul_assoc]
      exact ht
    · by_cases he : ∃ a, d ∉ fc G ∧ f * a * d = g * a
      · obtain ⟨a, hd, ha⟩ := he
        refine ⟨Subgroup.centralizer {d}, a, small_centralizer hd, fun t ht => ?_⟩
        have ht' : f * t * d = g * t := ht.2
        rw [Subgroup.mem_centralizer_singleton_iff]
        calc
          a⁻¹ * t * d = a⁻¹ * f⁻¹ * (f * t * d) := by group
          _ = a⁻¹ * f⁻¹ * (f * a * d) * a⁻¹ * t := by rw [ha, ht']; group
          _ = d * (a⁻¹ * t) := by group
      · exact ⟨fc G, 1, hi, fun t ht => (he ⟨t, ht⟩).elim⟩
  obtain ⟨t, ht⟩ := avoid bad h
  exact ⟨t, fun f hf p hp => ht (.inl (⟨f, hf⟩, ⟨p, hp⟩)),
    fun d hd hd' f hf g hg eq =>
      ht (.inr (⟨d, hd⟩, ⟨f, hf⟩, ⟨g, hg⟩)) ⟨hd', eq⟩⟩

open Classical in
def shift (F : Finset G) (t : G) : Finset G := F.image (· * t)

theorem mem_shift {F : Finset G} {x t : G} :
    x ∈ shift F t ↔ ∃ f ∈ F, f * t = x := by
  classical
  exact mem_image

open Classical in
theorem card_shift (F : Finset G) (t : G) : (shift F t).card = F.card :=
  card_image_of_injective _ (fun _ _ h => mul_right_cancel h)

/-- A finite memory of all earlier blocks suffices. The difference test in
the last line is directional, so the middle line handles both orientations. -/
theorem blocks [Countable G] (hi : ¬ (fc G).FiniteIndex) (F : ℕ → Finset G) :
    ∃ (u : ℕ → G) (D : ℕ → Finset G),
      (∀ d, ∃ N, ∀ n ≥ N, d ∈ D n) ∧
      (∀ i j, i < j → ∀ x ∈ shift (F i) (u i), ∀ y ∈ shift (F j) (u j),
        x⁻¹ * y ∉ fc G ∧ ∀ d ∈ D j, x * d ≠ y ∧ y * d ≠ x) ∧
      (∀ i, ∀ x ∈ shift (F i) (u i), ∀ y ∈ shift (F i) (u i),
        ∀ d ∈ D i, x * d = y → d ∈ fc G) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat G
  let D (n : ℕ) := (range (n+1)).image e
  let P (n : ℕ) (S : Finset G) :=
    S ∪ (D n).biUnion (fun d => shift S d ∪ shift S d⁻¹)
  choose t hcos hdiff using fun (n : ℕ) (S : Finset G) => place hi (F n) (P n S) (D n)
  let S : ℕ → Finset G := Nat.rec ∅ fun n s => s ∪ shift (F n) (t n s)
  let u (n : ℕ) := t n (S n)
  have hs (n : ℕ) : S (n+1) = S n ∪ shift (F n) (u n) := rfl
  have hm : Monotone S := monotone_nat_of_le_succ fun n => by
    rw [hs]; exact subset_union_left
  refine ⟨u, D, ?_, ?_, ?_⟩
  · intro d
    obtain ⟨N, rfl⟩ := he d
    exact ⟨N, fun n hn => mem_image.mpr ⟨N, mem_range.mpr (by omega), rfl⟩⟩
  · intro i j hij x hx y hy
    have hx' : x ∈ S j := hm (show i + 1 ≤ j from hij) (by
      rw [hs]; exact mem_union_right _ hx)
    obtain ⟨g, hg, rfl⟩ := mem_shift.mp hy
    have h (p) (hp : p ∈ P j (S j)) : p⁻¹ * (g * u j) ∉ fc G :=
      hcos j (S j) g hg p hp
    refine ⟨h x (mem_union_left _ hx'), fun d hd => ?_⟩
    have ne (p) (hp : p ∈ shift (S j) d ∪ shift (S j) d⁻¹) : p ≠ g * u j := by
      intro hp'
      apply h p (mem_union_right _ (mem_biUnion.mpr ⟨d, hd, hp⟩))
      rw [hp', inv_mul_cancel]
      exact (fc G).one_mem
    exact ⟨ne _ (mem_union_left _ (mem_shift.mpr ⟨x, hx', rfl⟩)),
      fun eq => ne _ (mem_union_right _ (mem_shift.mpr ⟨x, hx', rfl⟩))
        (by rw [← eq, mul_inv_cancel_right])⟩
  · intro i x hx y hy d hd eq
    obtain ⟨f, hf, rfl⟩ := mem_shift.mp hx
    obtain ⟨g, hg, rfl⟩ := mem_shift.mp hy
    exact Classical.byContradiction fun hn => hdiff i (S i) d hd hn f hf g hg eq

/-- Every sequence of finite shapes has right translates whose union contains
no product of two infinite sets. This statement needs no amenability. -/
theorem obstruction [Countable G] (hi : ¬ (fc G).FiniteIndex) (F : ℕ → Finset G) :
    ∃ u : ℕ → G, ¬ Rectangle {x | ∃ i, x ∈ shift (F i) (u i)} := by
  classical
  obtain ⟨u, D, he, hcross, hin⟩ := blocks hi F
  let X (n : ℕ) := shift (F n) (u n)
  refine ⟨u, ?_⟩
  rintro ⟨B, C, hB, hC, hBC⟩
  obtain ⟨c, hc⟩ := hC.nonempty
  have hcol (c' : G) (hc' : c' ∈ C) : c⁻¹ * c' ∈ fc G := by
    obtain ⟨N, hN⟩ := he (c⁻¹ * c')
    have hb' : ((· * c) '' B).Infinite :=
      hB.image (fun _ _ _ _ h => mul_right_cancel h)
    obtain ⟨_, ⟨b, hb, rfl⟩, hout⟩ := hb'.exists_notMem_finset ((range N).biUnion X)
    obtain ⟨i, hx⟩ := hBC b hb c hc
    obtain ⟨j, hy⟩ := hBC b hb c' hc'
    have hni : N ≤ i := le_of_not_gt fun lt =>
      hout (mem_biUnion.mpr ⟨i, mem_range.mpr lt, hx⟩)
    have eq : b * c * (c⁻¹ * c') = b * c' := by group
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact ((hcross i j lt _ hx _ hy).2 _ (hN j (by omega)) |>.1 eq).elim
    · exact hin i _ hx _ hy _ (hN i hni) eq
    · exact ((hcross j i gt _ hy _ hx).2 _ (hN i hni) |>.2 eq).elim
  obtain ⟨b, hb⟩ := hB.nonempty
  obtain ⟨i, hx⟩ := hBC b hb c hc
  have hc' : ((b * ·) '' C).Infinite := hC.image (fun _ _ _ _ h => mul_left_cancel h)
  obtain ⟨_, ⟨c', hc', rfl⟩, hout⟩ := hc'.exists_notMem_finset (X i)
  obtain ⟨j, hy⟩ := hBC b hb c' hc'
  rcases lt_trichotomy i j with lt | rfl | gt
  · apply (hcross i j lt _ hx _ hy).1
    rw [show (b*c)⁻¹ * (b*c') = c⁻¹ * c' by group]
    exact hcol c' hc'
  · exact hout hy
  · apply (hcross j i gt _ hy _ hx).1
    rw [show (b*c')⁻¹ * (b*c) = (c⁻¹ * c')⁻¹ by group]
    exact (fc G).inv_mem (hcol c' hc')

open Classical

/-- The number of points lost under a specified translation is the size
of this set. The overlap ratio in the question is one minus that loss ratio. -/
def lost (F : Finset G) (f : G → G) := F.filter fun x => f x ∉ F

omit [Group G] in
theorem mem_lost {F : Finset G} {f : G → G} {x : G} :
    x ∈ lost F f ↔ x ∈ F ∧ f x ∉ F := mem_filter

def Invariant (op : G → G → G) (F : ℕ → Finset G) : Prop :=
  ∀ g k, ∃ N, ∀ n ≥ N, k * (lost (F n) (op g)).card ≤ (F n).card

def Left (F : ℕ → Finset G) := Invariant (fun g x => g * x) F
def Right (F : ℕ → Finset G) := Invariant (fun g x => x * g) F

def Positive (F : ℕ → Finset G) (A : Set G) : Prop :=
  ∃ k : ℕ, ∀ N, ∃ n ≥ N, (F n).card ≤ k * ((F n).filter (· ∈ A)).card

def Forces (test : (ℕ → Finset G) → Prop) : Prop :=
  ∀ (F : ℕ → Finset G), (∀ n, (F n).Nonempty) → test F →
    ∀ A : Set G, Positive F A → Rectangle A

/-- The statement from Moreira, Richter and Robertson used for the upper bound. -/
def TwoSidedResult (G : Type*) [Group G] : Prop :=
  Forces (fun F : ℕ → Finset G => Left F ∧ Right F)

theorem translate_left {F : ℕ → Finset G} (hl : Left F) (u : ℕ → G) :
    Left (fun n => shift (F n) (u n)) := by
  intro g k
  obtain ⟨N, h⟩ := hl g k
  refine ⟨N, fun n hn => ?_⟩
  change k * (lost (shift (F n) (u n)) (g * ·)).card ≤ (shift (F n) (u n)).card
  rw [card_shift]
  refine le_trans (Nat.mul_le_mul_left k ?_) (h n hn)
  refine le_trans (b := (shift (lost (F n) (g * ·)) (u n)).card)
    (card_le_card ?_) (card_shift _ _).le
  intro x hx
  obtain ⟨hx, hout⟩ := mem_filter.mp hx
  obtain ⟨a, ha, rfl⟩ := mem_shift.mp hx
  refine mem_shift.mpr ⟨a, mem_filter.mpr ⟨ha, fun hbad => ?_⟩, rfl⟩
  exact hout (mem_shift.mpr ⟨_, hbad, mul_assoc g a (u n)⟩)

theorem left_fails [Countable G] (hi : ¬ (fc G).FiniteIndex)
    (F : ℕ → Finset G) (hne : ∀ n, (F n).Nonempty) (hl : Left F) :
    ¬ Forces (@Left G _) := by
  obtain ⟨u, hu⟩ := obstruction hi F
  intro hf
  apply hu
  refine hf _ (fun n => ?_) (translate_left hl u) _ ?_
  · obtain ⟨x, hx⟩ := hne n
    exact ⟨_, mem_shift.mpr ⟨x, hx, rfl⟩⟩
  · refine ⟨1, fun N => ⟨N, le_rfl, ?_⟩⟩
    rw [one_mul]
    exact card_le_card fun x hx => mem_filter.mpr ⟨hx, N, hx⟩

/-- Enlarge each finite set by the same finite family of right translates. -/
def expand (T F : Finset G) := T.biUnion fun t => shift F t

theorem mem_expand {T F : Finset G} {y : G} :
    y ∈ expand T F ↔ ∃ t ∈ T, ∃ x ∈ F, x * t = y := by
  simp only [expand, mem_biUnion, mem_shift]

theorem card_expand (T F : Finset G) : (expand T F).card ≤ T.card * F.card := by
  apply card_biUnion_le.trans
  simp [card_shift]

theorem sub_expand {T : Finset G} (ht : 1 ∈ T) (F : Finset G) : F ⊆ expand T F :=
  fun x hx => mem_expand.mpr ⟨1, ht, x, hx, mul_one _⟩

theorem expand_positive {T : Finset G} (ht : 1 ∈ T) {F : ℕ → Finset G} {A : Set G}
    (hp : Positive F A) : Positive (fun n => expand T (F n)) A := by
  obtain ⟨k, hk⟩ := hp
  refine ⟨T.card * k, fun N => ?_⟩
  obtain ⟨n, hn, h⟩ := hk N
  refine ⟨n, hn, (card_expand T (F n)).trans ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left _
    (card_le_card (filter_subset_filter _ (sub_expand ht (F n))))))

def losses (D F : Finset G) := D.biUnion (fun d => lost F (d * ·))

theorem losses_bound {F : ℕ → Finset G} (hl : Left F) (D : Finset G) (k : ℕ) :
    ∃ N, ∀ n ≥ N, k * (losses D (F n)).card ≤ (F n).card := by
  induction D using Finset.induction_on generalizing k with
  | empty => exact ⟨0, fun n _ => by simp [losses]⟩
  | @insert d D _ ih =>
    obtain ⟨M, hM⟩ := hl d (k+k)
    obtain ⟨N, hN⟩ := ih (k+k)
    refine ⟨max M N, fun n hn => ?_⟩
    have h := hM n (le_trans (le_max_left _ _) hn)
    have h' := hN n (le_trans (le_max_right _ _) hn)
    have hc : (losses (insert d D) (F n)).card ≤
        (lost (F n) (d * ·)).card + (losses D (F n)).card := by
      rw [losses, biUnion_insert]; exact card_union_le _ _
    refine (Nat.mul_le_mul_left k hc).trans ?_
    rw [Nat.mul_add]
    rw [Nat.add_mul] at h h'
    dsimp only at h
    omega

/-- Each action on an enlarged block can be simulated by finitely many
left moves on the original block. -/
theorem expand_invariant {F : ℕ → Finset G} (hl : Left F) {T : Finset G} (ht : 1 ∈ T)
    (op : G → G → G)
    (moves : ∀ g, ∃ D : Finset G, ∀ x, ∀ t ∈ T, ∃ d ∈ D, ∃ v ∈ T,
      op g (x * t) = d * x * v) :
    Invariant op (fun n => expand T (F n)) := by
  intro g k
  obtain ⟨D, hd⟩ := moves g
  obtain ⟨N, hn⟩ := losses_bound hl D (k * T.card)
  refine ⟨N, fun n h => ?_⟩
  have sub : lost (expand T (F n)) (op g) ⊆ expand T (losses D (F n)) := by
    intro y hy
    obtain ⟨hy, he⟩ := mem_filter.mp hy
    obtain ⟨t, hT, x, hx, rfl⟩ := mem_expand.mp hy
    obtain ⟨d, hd', v, hv, eq⟩ := hd x t hT
    refine mem_expand.mpr ⟨t, hT, x, mem_biUnion.mpr
      ⟨d, hd', mem_filter.mpr ⟨hx, fun hmem => ?_⟩⟩, rfl⟩
    exact he (mem_expand.mpr ⟨v, hv, _, hmem, eq.symm⟩)
  refine (Nat.mul_le_mul_left k ((card_le_card sub).trans (card_expand _ _))).trans ?_
  rw [← Nat.mul_assoc]
  exact (hn n h).trans (card_le_card (sub_expand ht _))

theorem left_suffices (hi : (fc G).FiniteIndex) (mrr : TwoSidedResult G) :
    Forces (@Left G _) := by
  obtain ⟨R, hR, h1⟩ := (fc G).exists_isComplement_right 1
  let T := hR.finite_right.toFinset
  have ht : (1 : G) ∈ T := (hR.finite_right.mem_toFinset).mpr h1
  intro F hne hl A hp
  apply mrr (fun n => expand T (F n)) (fun n => (hne n).mono (sub_expand ht _))
    _ A (expand_positive ht hp)
  constructor
  · apply expand_invariant hl ht
    exact fun g => ⟨{g}, fun x t h => ⟨g, mem_singleton_self g, t, h, (mul_assoc ..).symm⟩⟩
  · apply expand_invariant hl ht
    intro g
    let v (t : G) : G := hR.toRightFun (t * g)
    let a (t : G) := t * g * (v t)⁻¹
    have ha (t : G) : (conjugatesOf (a t)).Finite := hR.mul_inv_toRightFun_mem (t * g)
    refine ⟨T.biUnion fun t => (ha t).toFinset, fun x t h => ?_⟩
    refine ⟨x * a t * x⁻¹, mem_biUnion.mpr ⟨t, h, (ha t).mem_toFinset.mpr
      (isConj_iff.mpr ⟨x, rfl⟩)⟩, v t, hR.finite_right.mem_toFinset.mpr
      (hR.toRightFun (t * g)).property, ?_⟩
    unfold a
    group

/-- Invert the sets, swap the factors and reverse the translation side. -/
theorem turn {op op' : G → G → G}
    (rev : ∀ g x, op g x⁻¹ = (op' g⁻¹ x)⁻¹)
    (hf : Forces (Invariant op)) : Forces (Invariant op') := by
  intro F hn hi A hp
  let I (n : ℕ) := (F n).image (·⁻¹)
  have hn' (n) : (I n).Nonempty := (hn n).image _
  have hc (n) : (I n).card = (F n).card := card_image_of_injective _ inv_injective
  have hi' : Invariant op I := by
    intro g k
    obtain ⟨N, h⟩ := hi g⁻¹ k
    refine ⟨N, fun n hn => ?_⟩
    rw [hc]
    refine (Nat.mul_le_mul_left k ?_).trans (h n hn)
    refine card_le_card_of_injOn (·⁻¹) ?_ inv_injective.injOn
    intro y hy
    obtain ⟨hy, he⟩ := mem_filter.mp hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    change (x⁻¹)⁻¹ ∈ lost (F n) (op' g⁻¹)
    rw [inv_inv]
    exact mem_filter.mpr ⟨hx, fun hx' => he (mem_image.mpr ⟨_, hx', (rev g x).symm⟩)⟩
  have hp' : Positive I {x | x⁻¹ ∈ A} := by
    obtain ⟨k, hk⟩ := hp
    refine ⟨k, fun N => ?_⟩
    obtain ⟨n, hn, hn'⟩ := hk N
    refine ⟨n, hn, (hc n).le.trans (hn'.trans (Nat.mul_le_mul_left k ?_))⟩
    refine card_le_card_of_injOn (·⁻¹) ?_ inv_injective.injOn
    intro y hy
    obtain ⟨hy, ha⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_image.mpr ⟨y, hy, rfl⟩, show (y⁻¹)⁻¹ ∈ A by rwa [inv_inv]⟩
  obtain ⟨B, C, hB, hC, hBC⟩ := hf I hn' hi' _ hp'
  refine ⟨(·⁻¹) '' C, (·⁻¹) '' B, hC.image inv_injective.injOn,
    hB.image inv_injective.injOn, ?_⟩
  rintro _ ⟨c, hc', rfl⟩ _ ⟨b, hb, rfl⟩
  rw [← mul_inv_rev]
  exact hBC b hb c hc'

theorem side_iff : Forces (@Left G _) ↔ Forces (@Right G _) := by
  constructor
  · exact turn (op := fun g x : G => g*x) (op' := fun g x => x*g)
      (fun g x => by simp)
  · exact turn (op := fun g x : G => x*g) (op' := fun g x => g*x)
      (fun g x => by simp)

/-- Exact dichotomy, with countability, the existence of a left Følner
sequence and the published two-sided implication displayed as hypotheses. -/
theorem classification [Countable G] (F : ℕ → Finset G)
    (hne : ∀ n, (F n).Nonempty) (hl : Left F) (mrr : TwoSidedResult G) :
    (Forces (@Left G _) ↔ (fc G).FiniteIndex) ∧
    (Forces (@Right G _) ↔ (fc G).FiniteIndex) := by
  have h : Forces (@Left G _) ↔ (fc G).FiniteIndex :=
    ⟨fun h => Classical.byContradiction fun hi => left_fails hi F hne hl h,
      fun hi => left_suffices hi mrr⟩
  exact ⟨h, side_iff.symm.trans h⟩

theorem neither : ¬ Forces (fun _ : ℕ → Finset G => True) := by
  intro h
  have hrec := h (fun _ => {1}) (fun _ => singleton_nonempty _) trivial {1}
    ⟨1, fun N => ⟨N, le_rfl, by simp; exact ⟨1, by simp⟩⟩⟩
  obtain ⟨B, C, hB, hC, hbc⟩ := hrec
  obtain ⟨b, hb⟩ := hB.nonempty
  exact (hC.image (f := (b * ·)) (fun _ _ _ _ eq => mul_left_cancel eq))
    ((Set.finite_singleton (1 : G)).subset (by
      rintro _ ⟨c, hc, rfl⟩
      exact hbc b hb c hc))

/-- If finite groups are included literally, even both tests fail. -/
theorem finite_case [Finite G] : ¬ TwoSidedResult G := by
  let := Fintype.ofFinite G
  intro h
  have inv (op : G → G → G) : Invariant op (fun _ => univ) :=
    fun _ _ => ⟨0, fun n _ => by simp [lost]⟩
  obtain ⟨B, _, hB, _⟩ := h (fun _ => univ) (fun _ => univ_nonempty)
    ⟨inv _, inv _⟩ Set.univ ⟨1, fun N => ⟨N, le_rfl, by simp⟩⟩
  exact hB (Set.toFinite _)

namespace Example

/-- Finitary permutations of the naturals. -/
def finitary : Subgroup (Equiv.Perm ℕ) where
  carrier := {p | ∃ n, ∀ i ≥ n, p i = i}
  one_mem' := ⟨0, fun _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨max n m, fun i hi => ?_⟩
    rw [Equiv.Perm.mul_apply, hm i (by omega), hn i (by omega)]
  inv_mem' := by
    rintro a ⟨n, hn⟩
    refine ⟨n, fun i hi => ?_⟩
    exact a.symm_apply_eq.mpr (hn i hi).symm

abbrev Γ := ↥finitary

def swap (a b : ℕ) : Γ :=
  ⟨Equiv.swap a b, max a b + 1, fun i hi =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩

instance : Infinite Γ := by
  apply Infinite.of_injective (swap 0)
  intro i j h
  have eq := Equiv.congr_fun (congrArg Subtype.val h) 0
  change Equiv.swap 0 i 0 = Equiv.swap 0 j 0 at eq
  simpa using eq

/-- A permutation moving a point has infinitely many conjugates, as the
image of that point under the conjugates is unbounded. -/
theorem trivial_fc : fc Γ = ⊥ := by
  apply (fc Γ).eq_bot_iff_forall.mpr
  intro p hp
  change (conjugatesOf p).Finite at hp
  apply Subtype.ext
  apply Equiv.Perm.ext
  intro i
  change p.val i = i
  by_contra ne
  obtain ⟨M, hM⟩ := (hp.image (fun q => q.val i)).bddAbove
  let j := max M i + 1
  let t := swap (p.val i) j
  have hle : (t * p * t⁻¹).val i ≤ M :=
    hM (Set.mem_image_of_mem _ (show t * p * t⁻¹ ∈ conjugatesOf p
      from isConj_iff.mpr ⟨t, rfl⟩))
  change (Equiv.swap (p.val i) j) (p.val ((Equiv.swap (p.val i) j)⁻¹ i)) ≤ M at hle
  have hij : i ≠ j := by unfold j; omega
  rw [Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne (Ne.symm ne) hij,
    Equiv.swap_apply_left] at hle
  unfold j at hle
  omega

def level (n : ℕ) : Set Γ := {p | ∀ i ≥ n, p.val i = i}

theorem finite_level (n : ℕ) : (level n).Finite := by
  have hb (p : level n) (i : Fin n) : p.val.val i < n := by
    by_contra! ge
    have h := p.val.val.injective (p.property _ ge)
    omega
  let f (p : level n) (i : Fin n) : Fin n := ⟨_, hb p i⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective f
  intro p q he
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.Perm.ext
  intro i
  by_cases hi : i < n
  · exact congrArg Fin.val (congrFun he ⟨i, hi⟩)
  · exact (p.property i (by omega)).trans (q.property i (by omega)).symm

instance : Countable Γ := by
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion fun n => (finite_level n).countable).mono
  intro p _
  exact Set.mem_iUnion.mpr p.property

def levels (n : ℕ) := (finite_level n).toFinset

theorem ne_levels (n) : (levels n).Nonempty :=
  ⟨1, (finite_level n).mem_toFinset.mpr (fun _ _ => rfl)⟩

theorem amenable : Left levels ∧ Right levels := by
  have closed {n} {p q : Γ} (hp : p ∈ levels n) (hq : q ∈ levels n) :
      p * q ∈ levels n := by
    have hp' := (finite_level n).mem_toFinset.mp hp
    have hq' := (finite_level n).mem_toFinset.mp hq
    apply (finite_level n).mem_toFinset.mpr
    intro i hi
    change p.val (q.val i) = i
    rw [hq' i hi, hp' i hi]
  have inv (op : Γ → Γ → Γ)
      (h : ∀ {n} {p q}, p ∈ levels n → q ∈ levels n → op p q ∈ levels n) :
      Invariant op levels := by
    intro g k
    obtain ⟨N, hN⟩ := g.property
    refine ⟨N, fun n hn => ?_⟩
    have hg := (finite_level n).mem_toFinset.mpr (show g ∈ level n from
      fun i hi => hN i (hn.trans hi))
    have hl : lost (levels n) (op g) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨hp, ho⟩ := mem_lost.mp hp
      exact ho (h hg hp)
    rw [hl, card_empty, Nat.mul_zero]
    exact Nat.zero_le _
  exact ⟨inv _ (fun hp hq => closed hp hq), inv _ (fun hp hq => closed hq hp)⟩

/-- Unconditional negative answer for each single assumption. -/
theorem counterexample :
    (Left levels ∧ Right levels) ∧ ¬ Forces (@Left Γ _) ∧ ¬ Forces (@Right Γ _) := by
  have hi : ¬ (fc Γ).FiniteIndex := by
    rw [trivial_fc, Subgroup.not_finiteIndex_iff, Subgroup.index_bot]
    exact Nat.card_eq_zero_of_infinite
  have h := left_fails hi levels ne_levels amenable.1
  exact ⟨amenable, h, fun hr => h (side_iff.mpr hr)⟩

end Example
end OneSided

#check OneSided.obstruction
#check OneSided.classification
#check OneSided.Example.counterexample
#print axioms OneSided.place
#print axioms OneSided.obstruction
#print axioms OneSided.left_fails
#print axioms OneSided.left_suffices
#print axioms OneSided.side_iff
#print axioms OneSided.classification
#print axioms OneSided.neither
#print axioms OneSided.finite_case
#print axioms OneSided.Example.counterexample
