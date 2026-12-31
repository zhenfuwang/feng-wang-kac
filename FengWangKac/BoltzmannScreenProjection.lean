import FengWangKac.BoltzmannDissipativeChaos
import FengWangKac.BoltzmannRestartPairChaos

/-! # A one-particle correction at the scale of the empirical statistic -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Screen
open JointEntropyPair Sharp Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal Restart Dissipative
open Finset
variable {K₀ : Pair → ℝ} {e₀ : ℕ → ℝ → ℝ}
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}
variable {z y₀ z₀' x₀' : State n} {W' : Rate} {i₀ : ℕ}
variable {ℓ : Filter ι} [ℓ.IsCountablyGenerated] {U₀ : ι → State n}
variable {D₀ H : Event → ℝ} {G₀ : Pair → ℝ} {e : Event} {Y₀ : Attempt n}

/-- The projection can have a small bias. Its exponential moment is
normalized before taking the product over particles. -/
structure Drift (μ : Measure Velocity) (n : ℕ) (h : Velocity → ℝ) : Prop where
  measurable : Measurable h
  mgf : Expected μ (fun v => exp (h v)) (exp (2 / n))

variable [IsProbabilityMeasure μ]

theorem drift_of_moments (hm : Measurable h) (hu : ∀ᵐ v ∂μ, |h v| ≤ 1)
    (ha : Expected μ h ((n:ℝ)⁻¹))
    (hb : Expected μ (fun v => h v ^ 2) ((n:ℝ)⁻¹)) : Drift μ n h := by
  have he : Expected μ (fun v => 1 + h v + h v ^ 2) (exp (2/n)) := by
    refine (((Expected.const μ 1).add ha).add hb).trans ?_
    have hx := add_one_le_exp (2/(n:ℝ))
    rw [div_eq_mul_inv] at hx ⊢
    linarith only [hx]
  refine ⟨hm,he.mono_ae hm.exp (ae_of_all _ fun _ => (exp_pos _).le) ?_⟩
  filter_upwards [hu] with v hv
  linarith only [(le_abs_self _).trans (abs_exp_sub_one_sub_id_le hv)]

theorem drift_of_uniform (hm : Measurable h) (hn : 0 < n)
    (hu : ∀ᵐ v ∂μ, |h v| ≤ (√(n:ℝ))⁻¹)
    (ha : Expected μ h ((n:ℝ)⁻¹)) : Drift μ n h := by
  have hp : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  refine drift_of_moments hm (hu.mono fun _ hv => hv.trans (inv_le_one_of_one_le₀ hp)) ha ?_
  have hc : Expected μ (fun _ => (n:ℝ)⁻¹) ((n:ℝ)⁻¹) :=
    ⟨integrable_const _,by simp⟩
  refine hc.mono_ae (hm.pow_const _) (ae_of_all _ fun _ => sq_nonneg _) ?_
  filter_upwards [hu] with v hv
  simpa only [sq_abs,inv_pow,Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)] using
    pow_le_pow_left₀ (abs_nonneg _) hv 2

theorem Drift.total (hd : Drift μ n h) (hn : 0 < n) :
    Expected (law μ n) (fun X => exp (∑ i, h (X i))) (exp 2) := by
  simp only [exp_sum]
  refine ⟨Integrable.fintype_prod (μ := fun _ => μ) (f := fun _ y => exp (h y))
    (fun _ => hd.mgf.integrable),?_⟩
  rw [law,integral_fintype_prod_eq_prod (fun _ y => exp (h y)),prod_const,card_univ,
    Fintype.card_fin]
  refine (pow_le_pow_left₀ (integral_nonneg fun _ => (exp_pos _).le) hd.mgf.le n).trans_eq ?_
  rw [← exp_nat_mul,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

theorem Drift.tail (hd : Drift μ n h) (hn : 0 < n) (r : ℝ) :
    Expected (law μ n) (fun X => max ((∑ i, h (X i)) - r) 0) (Sample.signCost r) := by
  have hm := hd.measurable
  have ht : Measurable (fun X : Configuration n => ∑ i, h (X i)) := by fun_prop
  have he : Expected (law μ n) (fun X => exp (1 * ∑ i, h (X i))) (exp 2) := by
    simpa only [one_mul] using hd.total hn
  refine (Sample.exponential_tail ht zero_lt_one he r).trans ?_
  rw [inv_one,one_mul,neg_mul,one_mul,Sample.signCost]
  have he₂ : exp 2 ≤ 512 * (2 * exp (1/2)) := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    have hx := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le (x := 1) (by norm_num))
    nlinarith [add_one_le_exp (1/2), exp_pos 1]
  linarith only [mul_le_mul_of_nonneg_left he₂ (exp_pos (-r)).le]

end Continuation.Fluctuation.Screen
end FengWangKac.Boltzmann
