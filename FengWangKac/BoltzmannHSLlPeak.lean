import FengWangKac.BoltzmannHSLlHeight
import FengWangKac.BoltzmannHSLlEntropy

/-! # Uniform upper bounds from one entropy-small time slice -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Damping
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}


/-- The full stopping argument uses the entropy at the entry time,
but the higher moment and Fisher bounds at the initial time. The
height and entropy threshold are uniform on a compact range of kinetic
exponents, and for all centres of the thermal reference. -/
theorem near_peak_uniform (hb : PowerAngles b β ν₀ (π/2) l D)
    (h₀ : VerySoft γ₀) (hT : 0 < T) (I U : ℝ) :
    ∃ n : ℕ, ∀ P : ℝ, ∃ M > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ ⦃γ Λ τ c C a A L s : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄ ⦃w : Velocity⦄,
      γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u τ c C a A L → Fisher.information (u 0) ≤ I →
      moment (2*(n+6)) (u 0) ≤ P → s ∈ Icc 0 τ →
      (∀ y, u s y ≤ U) → velocityEntropy (u s) (thermal T w) ≤ η →
      ∀ t ∈ Icc s τ, ∀ y, u t y < M := by
  obtain ⟨γ₁,n,α,h⟩ := split_exists h₀
  refine ⟨n,fun P => ?_⟩
  obtain ⟨K,_,hk⟩ := Uniform.moments hb h₀ n I P
  obtain ⟨M,hM,hU,δ,hδ,hm⟩ := h.height hb K (sobolevFactor ^ 6 * (I / 4) ^ 3) K U
    (thermalScale T)
  refine ⟨M,hM,δ^2/2,by positivity,?_⟩
  intro γ Λ τ c C a A L s u w hγ hg hd hu hI hP hs hi he
  have hγ' : VerySoft γ := ⟨h₀.1.trans_le hγ.1,hγ.2⟩
  refine below hu hb.folded hγ' hs hM (fun v => (hi v).trans_lt hU) ?_
  intro r hr v hv hh
  have hr' : r ∈ Icc 0 τ := ⟨hs.1.trans hr.1.le,hr.2⟩
  have hf := hu.slice r hr'
  have hK := hk hγ hg hd hu hI hP r hr'
  have hn := h.degree
  have h₂ := (Uniform.moment_le hf (by omega : 0 < n) (by omega : 2 ≤ n)).trans hK
  have ht := thermal_density hT w
  refine hm hγ' hγ.1 hf ⟨weight_int hf (by omega),hK⟩ ⟨weight_int hf (by decide),h₂⟩
    ((Fisher.regular_cubic hu hb hγ' hg hd hr').trans (Uniform.cubic_cap hI)) ht.integrable
    (fun y => (ht.pos y).le) ?_ (remain_near hu hb.folded hγ' hT hδ hs he ⟨hr.1.le,hr.2⟩) hv hh
  intro y
  unfold thermal bell
  exact mul_le_of_le_one_right (thermalScale_pos hT).le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (sq_nonneg _)))

theorem near_peak (hb : PowerAngles b β ν₀ (π/2) l D)
    (h₀ : VerySoft γ₀) (hT : 0 < T) (w : Velocity) (I U : ℝ) :
    ∃ n : ℕ, ∀ P : ℝ, ∃ M > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ ⦃γ Λ τ c C a A L s : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u τ c C a A L → Fisher.information (u 0) ≤ I →
      moment (2*(n+6)) (u 0) ≤ P → s ∈ Icc 0 τ →
      (∀ y, u s y ≤ U) → velocityEntropy (u s) (thermal T w) ≤ η →
      ∀ t ∈ Icc s τ, ∀ y, u t y < M := by
  obtain ⟨n,h⟩ := near_peak_uniform hb h₀ hT I U
  refine ⟨n,fun P => ?_⟩
  obtain ⟨M,hM,η,hη,h⟩ := h P
  exact ⟨M,hM,η,hη,fun _ _ _ _ _ _ _ _ _ _ => h (w := w)⟩

theorem near_peak_data (hb : PowerAngles b β ν₀ (π/2) l D)
    (h₀ : VerySoft γ₀) (hT : 0 < T) (w : Velocity) (f : Velocity → ℝ) (U : ℝ) :
    ∃ M > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ ⦃γ Λ τ c C a A L s : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u τ c C a A L → u 0 = f → s ∈ Icc 0 τ →
      (∀ y, u s y ≤ U) → velocityEntropy (u s) (thermal T w) ≤ η →
      ∀ t ∈ Icc s τ, ∀ y, u t y < M := by
  obtain ⟨n,h⟩ := near_peak hb h₀ hT w (Fisher.information f) U
  obtain ⟨M,hM,η,hη,h⟩ := h (moment (2*(n+6)) f)
  refine ⟨M,hM,η,hη,?_⟩
  intro γ Λ τ c C a A L s u hγ hg hd hu hu₀
  exact h hγ hg hd hu (by rw [hu₀]) (by rw [hu₀])

end Continuation.Damping
end FengWangKac.Boltzmann
