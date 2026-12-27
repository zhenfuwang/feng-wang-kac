import FengWangKac.BoltzmannJumpEntropy
import FengWangKac.BoltzmannTensor

/-! # The finite entropy identity for one pair of labels -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}
variable {W : Rate} {F : Configuration n → ℝ} {f : Velocity → ℝ}

variable {k : Fin n} {G : Configuration n → ℝ}

theorem tensor_ratio (hf : PositiveDensity f) (h : i ≠ j) (x : Attempt n) :
    tensorDensity f (nextState i j x) / tensorDensity f x.1 = gainRatio f (event i j x) := by
  have hr : remaining f (separate h x.1).2 ≠ 0 :=
    (Finset.prod_pos fun _ _ => hf.pos _).ne'
  rw [nextState,split_product h,split_product h x.1,separate_collide h,extract_collide h,
    mul_div_mul_right _ _ hr]
  rfl

def logPair (W : Rate) (F G : Configuration n → ℝ) (i j : Fin n) :=
  ∫ x, F x.1 * log (likelihood F G (nextState i j x) / likelihood F G x.1)
    ∂W.particleLaw i j

def costPair (W : Rate) (F G : Configuration n → ℝ) (i j : Fin n) :=
  ∫ x, G x.1 * ell (likelihood F G x.1) (likelihood F G (nextState i j x))
    ∂W.particleLaw i j

theorem logPair_eq (W : Rate) (F G : Configuration n → ℝ) (h : i ≠ j) :
    logPair W F G i j = ∫ x, (W.particle h).logFlux F G x ∂(W.particle h).law := by
  simp only [Jump.logFlux,Rate.particle_target]
  rfl

theorem costPair_eq (W : Rate) (F G : Configuration n → ℝ) (h : i ≠ j) :
    costPair W F G i j = ∫ x, (W.particle h).costFlux F G x ∂(W.particle h).law := by
  simp only [Jump.costFlux,Rate.particle_target]
  rfl

theorem excessPair_integral (hf : PositiveDensity f) (W : Rate) (F : Configuration n → ℝ)
    (h : i ≠ j) (V : Configuration n) :
    (∫ σ, (W.particle h).rate (V,σ) *
      (W.particle h).excessFlux F (tensorDensity f) (V,σ) ∂surface) =
      F V * excess W f (extract i j V) := by
  simp only [Jump.excessFlux,Rate.particle_target,tensor_ratio hf h]
  change (∫ σ, W (extract i j V,σ) * (F V * (gainRatio f (extract i j V,σ) - 1))
    ∂surface) = _
  simp_rw [mul_left_comm (W _) (F V),integral_const_mul]
  rfl

theorem excess_integrable (hf : PositiveDensity f) (h : i ≠ j)
    (hi : Integrable ((W.particle h).excessFlux F (tensorDensity f)) (W.particle h).law) :
    Integrable (fun V => F V * excess W f (extract i j V)) := by
  have he := ((W.particle h).law_integrable.mp hi).integral_prod_left
  simp_rw [excessPair_integral hf W F h] at he
  exact he

theorem pair_entropy (hf : PositiveDensity f) (h : i ≠ j)
    (hi : (W.particle h).FiniteTerms F (tensorDensity f)) :
    logPair W F (tensorDensity f) i j + costPair W F (tensorDensity f) i j =
      ∫ V, F V * excess W f (extract i j V) := by
  rw [logPair_eq W _ _ h,costPair_eq W _ _ h,hi.balance (tensorDensity_pos hf.pos),
    Jump.disintegrate hi.excess]
  simp_rw [excessPair_integral hf W F h]

end FengWangKac.Boltzmann
