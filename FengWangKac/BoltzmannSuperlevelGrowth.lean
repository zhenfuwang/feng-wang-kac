import FengWangKac.BoltzmannSuperlevelIteration
import FengWangKac.BoltzmannFocusPotential

/-! # Uniform local boundedness to the left from supercritical ball growth -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}

open Partial Partial.Smoothing LocalMass LocalMass.Interior LocalMass.Kato LocalMass.Kato.InteriorTrace
variable {κ : ℝ}

theorem loss_bound (hf : Density f) (hγ : VerySoft γ) (hj : -γ < j)
    (h : CapMass.Growth f 0 K j) (x : Velocity) :
    Expected volume (fun v => ‖v-x‖^γ * f v) (CapMass.budget (max K 1) j (-γ)) := by
  have hκ : 0 < -γ := by linarith [hγ.2]
  have hK := le_max_right K (1:ℝ)
  have hu : CapMass.Growth f 0 (max K 1) j := fun r hr hr' hr₀ =>
    (h r hr hr' hr₀).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  let r (i : ℕ) := (1/2:ℝ)^i
  have hr (i : ℕ) : 0 < r i := by unfold r; positivity
  have ht : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hh (i : ℕ) : Expected volume (Interior.cut f x (-γ) (r i))
      (CapMass.budget (max K 1) j (-γ)) := by
    have hw : CapMass.Growth f (r i) (max K 1) j := fun _ hs _ => hu _ hs hs.le
    exact (hw.ball hf hK (hκ.trans hj) x).full_cut hf (by linarith) hκ hj
      (hr i) (pow_le_one₀ (by norm_num) (by norm_num))
  refine expected_limit hh (fun i => cut_nn hf _ _ _) ?_
  filter_upwards [off_center x] with v hv
  have hd : 0 < ‖v-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht.eventually (ge_mem_nhds hd)] with i hi
  rw [Interior.cut,max_eq_right hi,neg_neg,mul_comm]

theorem left_bound (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hj : -γ < j) (h : CapMass.LeftGrowth u T j) :
    ∃ s ∈ Ico (0:ℝ) T, ∃ M > (0:ℝ), ∀ y ∈ Icc s T, ∀ᵐ v ∂volume, u y v ≤ M := by
  obtain ⟨s,hs,K,_,hk⟩ := h
  have hd := half_pos (sub_pos.mpr hs.2)
  obtain ⟨M,hM,hm⟩ := smoothing hl hb hs.1 hd
    (CapMass.budget_pos (le_max_right K 1) hj).le
    (fun y hy => loss_bound (hl.density y (hs.1.trans hy.1)) S.soft hj (hk y hy))
  exact ⟨s+(T-s)/2,⟨add_nonneg hs.1 hd.le,by linarith only [hs.2]⟩,M,hM,hm⟩

theorem regular_of_growth (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hj : -γ < j) (h : CapMass.LeftGrowth u T j) : LocallyBounded u T := by
  obtain ⟨s,hs,M,hM,hm⟩ := left_bound hl hb hj h
  obtain ⟨d,hd,L,hL,hh⟩ := right hl (hs.1.trans hs.2.le)
    ⟨M,hM.le,hm T (right_mem_Icc.mpr hs.2.le)⟩
  refine ⟨min (T-s) d,lt_min (sub_pos.mpr hs.2) hd,max M L,lt_max_of_lt_left hM,fun y hy => ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hy
  rcases le_total y T with h'|h'
  · exact (hm y ⟨by linarith only [hy.1,min_le_left (T-s) d],h'⟩).mono fun _ h =>
      h.trans (le_max_left M L)
  exact (hh y ⟨h',by linarith only [hy.2,min_le_right (T-s) d]⟩).mono fun _ h =>
    h.trans (le_max_right M L)

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity
