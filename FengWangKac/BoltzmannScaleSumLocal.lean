import FengWangKac.BoltzmannScaleSumBand

/-! # A localized vector field for each selected center -/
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

def localFlux (f g : Velocity → ℝ) (p r : ℝ) (x v : Velocity) :=
  ∑ i : Fin 3, Clipped.flux f (g * probe i p r x) (basis i) v

theorem localFlux_expected (hg : Cutoff g x K) (hf : LogSlice f c C a A L)
    (hp : 1 < p) (hr : 0 < r) :
    Expected volume (localFlux f g p r x) 0 := by
  have he := Expected.sum (u := fun i => Clipped.flux f (g * probe i p r x) (basis i))
    (b := fun _ => 0) Finset.univ fun i _ => by
      obtain ⟨hi,hz⟩ := Clipped.flux_identity hf (hg.field (probe_field hr hp i x))
        (ae_of_all _ fun v => (hg.regular _).mul (probe_deriv hr i p x v).differentiableAt)
        (norm_basis i).le
      exact ⟨hi,hz.le⟩
  simpa only [Finset.sum_const_zero] using he

theorem localFlux_ge (hg : Cutoff g x K) (hf : LogSlice f c C a A L)
    (hp : 1 < p) (hr : 0 < r) (v : Velocity) :
    g v * PeakSeries.totalFlux f p r x v ≤ localFlux f g p r x v + 3*K*trim x f v := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hg.flux_ineq hf hp hr i v
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  rw [mul_comm 3 K,mul_assoc K 3]
  exact h

theorem ball_lower (hg : Cutoff g x K) (hf : LogSlice f c C a A L)
    (hr : r ∈ Ioc (0:ℝ) 1) (p ν₀ : ℝ) (v : Velocity) :
    r^(-(2+ν₀)) * (closedBall x r).indicator f v ≤
      r^(-ν₀) * (g v * (r^(2*p-2)*Interior.cut f x (2*p) r v)) := by
  have hv := (hf.density.pos v).le
  have hr' := hr.1
  by_cases h : v ∈ closedBall x r
  · rw [indicator_of_mem h,hg.inner _ (closedBall_subset_closedBall hr.2 h),one_mul]
    rw [mem_closedBall,dist_eq_norm] at h
    rw [Interior.cut,max_eq_left h,mul_left_comm (r^(2*p-2)),← Real.rpow_add hr',
      mul_left_comm (r^(-ν₀)),← Real.rpow_add hr',show -ν₀+(2*p-2+-(2*p)) = -(2+ν₀) by ring,
      mul_comm]
  rw [indicator_of_notMem h,mul_zero]
  have hm := (hg.range v).1
  have hi : 0 ≤ Interior.cut f x (2*p) r v :=
    mul_nonneg hv (Real.rpow_nonneg (le_max_of_le_left hr'.le) _)
  positivity

theorem scale_bound (hg : Cutoff g x K) (hf : LogSlice f c C a A L)
    (hp : 1 < p) (hu : 2*p < 3) (ν₀ : ℝ) (i : ℕ) (v : Velocity) :
    let r := dy i
    let z := ‖logGradient f v‖
    3*slack p*(r^(-(2+ν₀)) * (closedBall x r).indicator f v) ≤
      2^p*(r^(2*p-2-ν₀)*localFlux f g p r x v +
        trim x f v * (3*K*r^(2*p-2-ν₀)+3*z*factorAt p ν₀ z i)) := by
  intro r z
  have hr : 0 < r := radius_pos i
  have hs := slack_pos hu
  have hk := hg.nonneg
  have hz : 0 ≤ z := norm_nonneg _
  have hw := band_nn hu hz ν₀ i
  refine (mul_le_mul_of_nonneg_left (ball_lower hg hf ⟨hr,radius_one i⟩ p ν₀ v)
    (by positivity : 0 ≤ 3*slack p)).trans ?_
  have he := mul_le_mul_of_nonneg_left (PeakSeries.pointwise hf hp hu x v i)
    (mul_nonneg (Real.rpow_nonneg hr.le (-ν₀)) (hg.range v).1)
  have hh := mul_le_mul_of_nonneg_left (localFlux_ge hg hf hp hr v)
    (Real.rpow_nonneg hr.le (2*p-2-ν₀))
  have ht := mul_le_mul_of_nonneg_right (hg.trim_le (fun v => (hf.density.pos v).le) v)
    (by positivity : 0 ≤ 3*z*factorAt p ν₀ z i)
  rw [← band_eq] at ht ⊢
  rw [sub_eq_add_neg (2*p-2),Real.rpow_add hr] at hh ⊢
  unfold z r at *
  linarith only [he,mul_le_mul_of_nonneg_left (add_le_add hh ht) (by positivity : 0 ≤ (2:ℝ)^p)]

end ScaleSum
end FengWangKac.Boltzmann.Continuation.Viscosity
