import FengWangKac.KacMomentumEnergy
import FengWangKac.SharpSmoothMixed

/-! # Exponential tests of the conserved momentum -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac.Sharp.Square

variable {n : ℕ} {P : ℝ → Configuration n → ℝ} {F : Configuration n → ℝ}
  {u : ℝ → Velocity → ℝ} {f g : Velocity → ℝ} {x e : Velocity} {t l L : ℝ}

def tilt (x : Velocity) (f : Velocity → ℝ) (v : Velocity) := exp ⟪x,v⟫_ℝ * f v

def mgf (f : Velocity → ℝ) (x : Velocity) := ∫ v, tilt x f v

def weight (x : Velocity) (p : Velocity × ℝ) := exp ⟪x,p.1⟫_ℝ

theorem weight_meas (x : Velocity) : Measurable (weight x) := by
  unfold weight
  fun_prop

theorem product (x : Velocity) (f : Velocity → ℝ) (V : Configuration n) :
    weight x (momentumEnergy V) * tensorDensity f V = tensorDensity (tilt x f) V := by
  simp only [weight,momentumEnergy,inner_sum,Real.exp_sum,tensorDensity,tilt,Finset.prod_mul_distrib]

theorem double (x : Velocity) (p : Velocity × ℝ) :
    weight ((2:ℝ) • x) p = weight x p ^ 2 := by
  rw [weight,weight,real_inner_smul_left,two_mul,exp_add,sq]

theorem conserved (hp : IsWeakKacSolution P) (h₀ : P 0 =ᵐ[volume] tensorDensity f)
    (ht : 0 ≤ t) (hi : Integrable (tilt x f)) :
    Integrable (fun V => weight x (momentumEnergy V) * P t V) ∧
      (∫ V, weight x (momentumEnergy V) * P t V) = mgf f x ^ n := by
  have he : (fun V => weight x (momentumEnergy V) * P 0 V) =ᵐ[volume]
      tensorDensity (tilt x f) := by
    filter_upwards [h₀] with V hV
    rw [hV,product]
  obtain ⟨h,h'⟩ := hp.preservesMomentumEnergyLaw ht (weight x) (weight_meas _)
    ((tensorDensity_integrable hi).congr he.symm)
  exact ⟨h,h'.trans ((integral_congr_ae he).trans (integral_tensorDensity _))⟩

theorem cauchy (hp : IsWeakKacSolution P) (h₀ : P 0 =ᵐ[volume] tensorDensity f)
    (ht : 0 ≤ t) (hi : Integrable (tilt x f)) (hg : ∀ v, 0 < g v)
    (hj : Integrable (tilt ((2:ℝ) • x) g))
    (hq : Integrable (fun V => P t V ^ 2 / tensorDensity g V)) :
    (mgf f x ^ 2) ^ n ≤ (∫ V, P t V ^ 2 / tensorDensity g V) * mgf g ((2:ℝ) • x) ^ n := by
  obtain ⟨h,he⟩ := conserved hp h₀ ht hi
  have hb := integral_cauchy_of_measurable hq h.aemeasurable
    (tensorDensity_integrable (N := n) hj) (by
      filter_upwards with V
      have hs := tensorDensity_pos hg V
      refine ⟨div_nonneg (sq_nonneg _) hs.le,?_,?_⟩
      · exact (tensorDensity_pos (fun v => mul_pos (exp_pos _) (hg v)) V).le
      rw [← product,double,mul_pow]
      apply le_of_eq
      field_simp)
  rw [he,integral_tensorDensity,← pow_mul,Nat.mul_comm,pow_mul] at hb
  exact hb.2

end FengWangKac.Sharp.Square
