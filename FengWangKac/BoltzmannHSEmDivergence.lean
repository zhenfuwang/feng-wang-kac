import FengWangKac.BoltzmannHSEmProbe

/-! # A mass bound from the divergence of the inverse radial field -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Critical
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}

namespace Moderate
open Fisher.LocalCap

variable {i : Fin 3} {v₀ : Velocity} {P Q I J H Y m : ℝ}

open Fisher.Clipped Higher

def totalCost (K B P a r R : ℝ) :=
  r^(-3/2:ℝ) * (a * (Two.ballCost B * R^2) + a⁻¹ * P) +
    (√R)⁻¹ * (K + remoteCost + B)

theorem charge_expected (hf : LogSlice f c C a A L) (hB : Expected volume (fun v => f v^3) B)
    (hi : Fisher.information f ≤ K) (ha : 0 < d) (hr : 0 < r) (hR : 0 < R)
    (hl : (∫ v in closedBall v₀ R, FisherAt f v) ≤ P) :
    Expected volume (charge f v₀ d r R) (totalCost K B P d r R) := by
  have h₁ : Expected (volume.restrict (closedBall v₀ R)) f (Two.ballCost B * R^2) :=
    ⟨hf.density.integrable.integrableOn,Two.ball hf.density hB hR _⟩
  have h₂ : Expected (volume.restrict (closedBall v₀ R)) (FisherAt f) P :=
    ⟨(fisherAt_int hf).integrableOn,hl⟩
  have h₃ : Expected volume (FisherAt f) K :=
    ⟨fisherAt_int hf,(fisherAt_integral hf).trans_le hi⟩
  have he := (h₁.scale ha.le).add (h₂.scale (inv_nonneg.mpr ha.le))
  have hn : Expected volume (nearCost f v₀ d R)
      (d * (Two.ballCost B * R^2) + d⁻¹ * P) := by
    refine ⟨IntegrableOn.integrable_indicator he.integrable measurableSet_closedBall,?_⟩
    rw [nearCost,integral_indicator measurableSet_closedBall]
    exact he.le
  have hh := (h₃.add (remote_expected hR v₀)).add hB
  exact (hn.scale (by positivity : 0 ≤ r^(-3/2:ℝ))).add
    (hh.scale (by positivity : 0 ≤ (√R)⁻¹))

def tested (f : Velocity → ℝ) (v₀ : Velocity) (d r R : ℝ) (i : Fin 3) (v : Velocity) :=
  flux f (probe i (5/4) r v₀) (basis i) v + charge f v₀ d r R v

theorem tested_expected (hf : LogSlice f c C a A L) (hr : 0 < r)
    (hc : Expected volume (charge f v₀ d r R) P) (i : Fin 3) :
    Expected volume (tested f v₀ d r R i) P := by
  obtain ⟨hj,hz⟩ := flux_identity hf (probe_field hr (by norm_num : (1:ℝ) < 5/4) i v₀)
    (ae_of_all _ fun v => (probe_deriv hr i _ v₀ v).differentiableAt) (norm_basis i).le
  have hh : Expected volume (flux f (probe i (5/4) r v₀) (basis i)) 0 := ⟨hj,hz.le⟩
  exact (hh.add hc).trans (by simp)

theorem tested_pointwise (hf : LogSlice f c C a A L) (hd : 0 < d)
    (hr : 0 < r) (hR : 0 < R) (v₀ v : Velocity) (i : Fin 3) :
    f v * fderiv ℝ (probe i (5/4) r v₀) v (basis i) ≤ tested f v₀ d r R i v := by
  have hh := (neg_le_abs (fderiv ℝ (logDensity f) v (basis i) * probe i (5/4) r v₀ v)).trans
    ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right (basis_bound f v i) (abs_nonneg _)))
  have hu := (mul_le_mul_of_nonneg_left hh (hf.density.pos v).le).trans
    (score_charge hf.density hd hr hR v₀ v i)
  rw [tested,flux_eq hf (probe_deriv hr i _ _ _).differentiableAt]
  linarith only [hu]

def factor : ℝ := 6 * 2^(5/4:ℝ)

theorem factor_pos : 0 < factor := by unfold factor; positivity

theorem mass_pointwise (hf : LogSlice f c C a A L) (hd : 0 < d)
    (hr : 0 < r) (hR : 0 < R) (v₀ v : Velocity) :
    (closedBall v₀ r).indicator f v ≤ 2*2^(5/4:ℝ)*r^(5/2:ℝ) *
      ∑ i : Fin 3, tested f v₀ d r R i v := by
  have hp := hf.density.pos v
  have h : (1/2) * (f v * inverse (5/4) r (v-v₀)) ≤ ∑ i : Fin 3, tested f v₀ d r R i v := by
    refine le_trans ?_ (Finset.sum_le_sum fun i _ => tested_pointwise hf hd hr hR v₀ v i)
    rw [← Finset.mul_sum]
    have hh := divergence_bound hr (by norm_num : (1:ℝ) < 5/4) v₀ v
    linarith only [mul_le_mul_of_nonneg_left hh hp.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  by_cases he : v ∈ closedBall v₀ r
  · have hl := inverse_ball hr (by norm_num : (1:ℝ) < 5/4) v₀ he
    rw [show (2:ℝ)*(5/4) = 5/2 by norm_num] at hl
    rw [indicator_of_mem he]
    exact (le_mul_of_one_le_right hp.le hl).trans_eq (by ring)
  rw [indicator_of_notMem he]
  have := inverse_pos hr (5/4) (v-v₀)
  positivity

theorem mass_estimate (hf : LogSlice f c C a A L)
    (hB : Expected volume (fun v => f v^3) B) (hi : Fisher.information f ≤ K)
    (hd : 0 < d) (hr : 0 < r) (hR : 0 < R)
    (hl : (∫ v in closedBall v₀ R, FisherAt f v) ≤ P) :
    (∫ v in closedBall v₀ r, f v) ≤ factor * r^(5/2:ℝ) * totalCost K B P d r R := by
  have hc := charge_expected hf hB hi hd hr hR hl
  have hh := Expected.sum (u := tested f v₀ d r R) (b := fun _ => totalCost K B P d r R)
    Finset.univ (fun i _ => tested_expected hf hr hc i)
  have he := hh.scale (by positivity : 0 ≤ 2*2^(5/4:ℝ)*r^(5/2:ℝ))
  rw [← integral_indicator measurableSet_closedBall]
  refine (integral_mono (hf.density.integrable.indicator measurableSet_closedBall) he.integrable
    (mass_pointwise hf hd hr hR v₀)).trans (he.le.trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,factor]
  norm_num
  ring

end Moderate


end FengWangKac.Boltzmann.Continuation.Critical
