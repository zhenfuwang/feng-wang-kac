import FengWangKac.BoltzmannHSEnHardy

/-! # Ball growth from a power bound on local information -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


namespace Nested
variable {H J G P Q V W' I j k ι : ℝ}

open Clipped Higher
variable {i : Fin 3}

theorem bill_expected (hf : LogSlice f c C a A L) (hp : 1 < P)
    (hu : 2*P < 3) (hr : 0 < r) (x : Velocity) (i : Fin 3)
    (hi : (∫ v, weighted (FisherAt f) x (P-1) r v) ≤ K) :
    Expected volume (bill f P r x i) ((slack P)⁻¹ * K) := by
  obtain ⟨hj,hz⟩ := flux_identity hf (probe_field hr hp i x)
    (ae_of_all _ fun v => (probe_deriv hr i P x v).differentiableAt) (norm_basis i).le
  have hh : Expected volume (Clipped.flux f (probe i P r x) (basis i)) 0 := ⟨hj,hz.le⟩
  have hm : Expected volume (weighted (FisherAt f) x (P-1) r) K :=
    ⟨weighted_int (fisherAt_pos hf.density) (fisherAt_int hf) hr (sub_pos.mpr hp) x,hi⟩
  exact (hh.add (hm.scale (inv_nonneg.mpr (slack_pos hu).le))).trans (by simp)

theorem mass_growth (hν : 0 < ν₀) (hu : ν₀ < 1) :
    ∃ N > (0:ℝ), ∀ ⦃c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄ ⦃x : Velocity⦄ ⦃r₀ J : ℝ⦄,
      LogSlice f c C a A L → 0 < r₀ → Growth (FisherAt f) x r₀ ν₀ J →
      Growth f x r₀ (2+ν₀) (N*J) := by
  let p := 1 + (1+ν₀)/4
  have h₁ : 1 < p := by unfold p; linarith
  have h₂ : 2*p < 3 := by unfold p; linarith
  have h₃ : ν₀ < 2*(p-1) := by unfold p; linarith
  have hs := slack_pos h₂
  obtain ⟨M,hM,h⟩ := weighted_bound hν (sub_pos.mpr h₁) h₃
  refine ⟨2^p/(3*slack p) * (3*(slack p)⁻¹ * M),by positivity,?_⟩
  intro c C a A L f x r₀ J hf hr₀ hm r hr
  have hx := hr₀.trans_le hr
  have hi := h (fisherAt_pos hf.density) (fisherAt_int hf) hr₀ hm r hr
  have hh := Expected.sum (u := bill f p r x)
    (b := fun _ => (slack p)⁻¹ * (M * J * r^(ν₀-2*(p-1)))) Finset.univ
      (fun i _ => bill_expected hf h₁ h₂ hx x i hi)
  have he := hh.scale (by positivity : 0 ≤ 2^p/(3*slack p) * r^(2*p))
  rw [← integral_indicator measurableSet_closedBall]
  refine (integral_mono (hf.density.integrable.indicator measurableSet_closedBall)
    he.integrable (localized hf hx h₁ h₂ x)).trans (he.le.trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    show (2+ν₀) = 2*p + (ν₀-2*(p-1)) by ring, Real.rpow_add hx]
  push_cast
  ring

end Nested
end Fisher.LocalCap
end FengWangKac.Boltzmann
