import FengWangKac.BoltzmannScaleSumLimit

/-! # Taking the supremum over centers separately at every scale -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScaleSum
open Appendix.Regularized Fisher Fisher.LocalCap Fisher.Clipped
open Higher (basis norm_basis)
open Fisher.LocalCap.Nested.Endpoint.Polynomial
open LocalMass LocalMass.Interior
open LogPeak
open MassTime (radius_pos radius_one)
local notation "dy" => MassTime.radius

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i k j₀ : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ j σ : ℝ}
variable {W : ℕ → ℝ} {X₀ : ℕ → Velocity} {Z₀ : ℝ → ℝ}
variable {μ : Measure ℝ} {a₀ a₁ a₂ a₃ a₄ : ℝ}

open Accumulated (mass)

theorem select (hl : S.Limit φ u) (j : ℝ) (ht : 0 ≤ t) (i : ℕ) :
    ∃ x, Accumulated.peak (u t) j (dy i) ≤ 2*((bracket x ^ j)^3 * mass (u t) (dy i) x) := by
  by_contra! hh
  have he : Accumulated.peak (u t) j (dy i) ≤ Accumulated.peak (u t) j (dy i) / 2 :=
    Accumulated.peak_le fun x => by linarith only [hh x]
  have hx := bracket_pos (0:Velocity)
  have hm := Accumulated.mass_nn (hl.density t ht) (dy i) 0
  linarith only [he,hh 0,mul_nonneg (by positivity : 0 ≤ (bracket (0:Velocity) ^ j)^3) hm]

theorem peak_sum (hl : S.Limit φ u) (ht : 0 ≤ t)
    (he : ∀ X₀ n, Expected volume (family (u t) j ν₀ X₀ n) B) (n : ℕ) :
    ∑ i ∈ Finset.range n, Accumulated.charge u (-(2+ν₀)) j i t ≤ 2*B := by
  choose X₀ hx using select hl j ht
  have hi := (hl.density t ht).integrable
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (he X₀ n).le zero_le_two)
  unfold family
  rw [integral_finset_sum _ (fun i _ => (show Integrable
    (tested (u t) j ν₀ (X₀ i) i) from ((hi.indicator measurableSet_closedBall).const_mul
      _).const_mul _)),Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold Accumulated.charge tested
  rw [max_eq_right ht,integral_const_mul,integral_const_mul,integral_indicator
    measurableSet_closedBall,mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (hx i) (Real.rpow_nonneg (radius_pos i).le _)

theorem charge_nn (hl : S.Limit φ u) (hj : 0 < j) (i : ℕ) (t : ℝ) :
    0 ≤ Accumulated.charge u α j i t := by
  have h := Accumulated.charge_nn hl hj i t
  exact mul_nonneg (Real.rpow_nonneg (radius_pos i).le _)
    (nonneg_of_mul_nonneg_right h (Real.rpow_pos_of_pos (radius_pos _) γ))

theorem charge_cont (hl : S.Limit φ u) (hj : 0 < j) (i : ℕ) :
    Continuous (Accumulated.charge u α j i) :=
  continuous_const.mul (Accumulated.continuous_peak hl hj ⟨radius_pos i,radius_one i⟩)

theorem integrated (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hj : 0 < j) :
    ∃ C > (0:ℝ), ∀ s t, 0 ≤ s → s ≤ t → ∀ n : ℕ,
      Expected (volume.restrict (Ioc s t))
        (fun y => ∑ i ∈ Finset.range n, Accumulated.charge u (-(2+ν₀)) j i y) (C*(1+(t-s))) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (3*j)
  have hk' : 0 < k := by exact_mod_cast lt_trans (by positivity : 0 < 3*j) hk
  obtain ⟨R,hR,hr⟩ := family_limit hl hb hu (by rw [mul_comm];exact hk.le) hk'
  obtain ⟨B,hB,hm⟩ := UniformScore.major_intervals k S hb
  refine ⟨2*R*B,by positivity,fun s t hs hst n => ?_⟩
  rw [mul_assoc (2*R)]
  refine ((hm φ s t hs hst).scale (by positivity : 0 ≤ 2*R)).mono_ae
    (Finset.measurable_fun_sum _ fun i _ => (charge_cont hl hj i).measurable)
    (ae_of_all _ fun y => Finset.sum_nonneg fun i _ => charge_nn hl hj _ _) ?_
  have he := ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_left hs)
    (le_refl (volume : Measure ℝ))) (PolynomialLimit.finite_cost (k+21) S φ (hs.trans hst))
  filter_upwards [ae_restrict_mem measurableSet_Ioc,he] with y hy hc
  have hy' := hs.trans_lt hy.1
  rw [mul_assoc]
  exact peak_sum hl hy'.le (hr y hy' hc) n

end ScaleSum
end FengWangKac.Boltzmann.Continuation.Viscosity
