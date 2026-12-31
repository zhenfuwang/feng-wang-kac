import FengWangKac.BoltzmannHSUxBudget
import FengWangKac.BoltzmannReference

/-! # Differentiability of product densities in particle L¹ -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Fluctuation
open Viscosity Viscosity.StrongLimit JointEntropyPair Sharp Sharp.Rosenthal Sums Appendix LongTime

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
open Finset

abbrev L1States (n : ℕ) := Lp ℝ 1 (volume : Measure (Configuration n))

variable {x y : Viscosity.Space} {a₁ : ℝ} {m₁ : Fin n → Viscosity.Space}

def pointTensor (m : Fin n → Viscosity.Space) (V : Configuration n) :=
  ∏ i, m i (V i)

theorem point_integrable (m : Fin n → Viscosity.Space) : Integrable (pointTensor m) :=
  Integrable.fintype_prod (μ := fun _ : Fin n => volume)
    (f := fun i => (m i : Velocity → ℝ)) fun i => L1.integrable_coeFn (m i)

def productL1 (m : Fin n → Viscosity.Space) : L1States n :=
  (point_integrable m).toL1 (pointTensor m)

theorem productL1_eq (m : Fin n → Viscosity.Space) :
    ⇑(productL1 m) =ᵐ[volume] pointTensor m := (point_integrable m).coeFn_toL1

theorem productL1_norm (m : Fin n → Viscosity.Space) :
    ‖productL1 m‖ = ∏ i, ‖m i‖ := by
  rw [L1.norm_eq_integral_norm]
  simp_rw [L1.norm_eq_integral_norm]
  refine Eq.trans (integral_congr_ae ((productL1_eq m).mono fun V h => congrArg norm h)) ?_
  simp only [pointTensor,norm_prod]
  exact integral_fintype_prod_eq_prod (μ := fun _ : Fin n => volume)
    (fun i v => ‖m i v‖)

theorem updated (m : Fin n → Viscosity.Space) (i : Fin n) (x : Viscosity.Space)
    (V : Configuration n) :
    pointTensor (Function.update m i x) V =
      x (V i) * ∏ j ∈ univ.erase i, m j (V j) := by
  rw [pointTensor,← mul_prod_erase _ _ (mem_univ i),Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem productL1_add (m : Fin n → Viscosity.Space) (i : Fin n) (x y : Viscosity.Space) :
    productL1 (Function.update m i (x+y)) =
      productL1 (Function.update m i x) + productL1 (Function.update m i y) := by
  apply Lp.ext
  filter_upwards [productL1_eq (Function.update m i (x+y)),Lp.coeFn_add
    (productL1 (Function.update m i x)) (productL1 (Function.update m i y)),
    productL1_eq (Function.update m i x),productL1_eq (Function.update m i y),
    ae_all_labels (n := n) (Lp.coeFn_add x y)] with V h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₂,Pi.add_apply,h₃,h₄,updated,updated,updated,h₅ i,Pi.add_apply,add_mul]

theorem productL1_smul (m : Fin n → Viscosity.Space) (i : Fin n) (a : ℝ) (x : Viscosity.Space) :
    productL1 (Function.update m i (a • x)) = a • productL1 (Function.update m i x) := by
  apply Lp.ext
  filter_upwards [productL1_eq (Function.update m i (a • x)),Lp.coeFn_smul a
    (productL1 (Function.update m i x)),productL1_eq (Function.update m i x),
    ae_all_labels (n := n) (Lp.coeFn_smul a x)] with V h₁ h₂ h₃ h₄
  rw [h₁,h₂,Pi.smul_apply,h₃,updated,updated,h₄ i,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc]

def tensorMap (n : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin n => Viscosity.Space)
    (L1States n) :=
  (MultilinearMap.mk' productL1 productL1_add productL1_smul).mkContinuous 1
    (fun m => (productL1_norm m).le.trans_eq (one_mul _).symm)

def tensorClass (n : ℕ) (f : Velocity → ℝ) := tensorMap n (fun _ => Viscosity.embed f)

def tensorSlope (n : ℕ) (f g : Velocity → ℝ) :=
  (tensorMap n).linearDeriv (fun _ => Viscosity.embed f) (fun _ => Viscosity.embed g)

theorem tensorClass_eq (hf : Integrable f) (n : ℕ) :
    ⇑(tensorClass n f) =ᵐ[volume] tensorDensity f := by
  refine (productL1_eq (fun _ : Fin n => Viscosity.embed f)).trans ?_
  filter_upwards [ae_all_labels (n := n) (ae_embed hf)] with V h
  exact prod_congr rfl fun i _ => h i

theorem tensor_hasDeriv (h : S.Limit φ u) (ht : 0 ≤ t) (n : ℕ) :
    HasDerivWithinAt (fun s => tensorClass n (u s))
      (tensorSlope n (u t) (Viscosity.flux b γ (u t))) (Ici 0) t := by
  have hh : HasDerivWithinAt (fun s (_ : Fin n) => Viscosity.embed (u s))
      (fun _ => Viscosity.embed (Viscosity.flux b γ (u t))) (Ici 0) t :=
    hasDerivWithinAt_pi.mpr (fun _ => derivative h ht)
  exact ((tensorMap n).hasFDerivAt _).comp_hasDerivWithinAt _ hh

theorem state_sum (s : Finset (Fin n)) (g : Fin n → L1States n) :
    ⇑(∑ i ∈ s, g i) =ᵐ[volume] fun V => ∑ i ∈ s, g i V := by
  induction s using Finset.induction_on with
  | empty => simpa using (Lp.coeFn_zero ℝ 1 (volume : Measure (Configuration n)))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (Lp.coeFn_add _ _).trans (ih.mono fun V h => congrArg (g i V + ·) h)

theorem tensorSlope_eq (hf : PositiveDensity f) (hg : Integrable (Q W f f)) (n : ℕ) :
    ⇑(tensorSlope n f (Q W f f)) =ᵐ[volume]
      fun V => (∑ i, projection W f (V i)) * tensorDensity f V := by
  rw [tensorSlope,ContinuousMultilinearMap.linearDeriv_apply]
  refine (state_sum _ _).trans ?_
  have hh (i : Fin n) := productL1_eq (Function.update (fun _ => Viscosity.embed f) i
    (Viscosity.embed (Q W f f)))
  filter_upwards [ae_all_iff.mpr hh,ae_all_labels (n := n) (ae_embed hf.integrable),
    ae_all_labels (n := n) (ae_embed hg)] with V he hf' hg'
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  refine (he i).trans ?_
  rw [updated,hg' i,← projection_product hf,tensorDensity,← mul_prod_erase _ _ (mem_univ i),
    mul_assoc]
  exact congrArg (projection W f (V i) * ·) (congrArg (f (V i) * ·)
    (prod_congr rfl fun j _ => hf' j))

theorem tensor_derivative_eq (h : S.Limit φ u) (ht : 0 ≤ t) (hp : PositiveDensity (u t))
    (n : ℕ) : ⇑(tensorSlope n (u t) (Viscosity.flux b γ (u t))) =ᵐ[volume]
      fun V => (∑ i, projection (full b γ) (u t) (V i)) * tensorDensity (u t) V := by
  rw [Viscosity.flux_eq]
  exact tensorSlope_eq hp (pair_finite h ht).generator.integral_prod_left n

end FengWangKac.Boltzmann.Continuation.Fluctuation
