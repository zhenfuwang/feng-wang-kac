import FengWangKac.BoltzmannHSLlGlobal

/-! # Global very soft solutions throughout a uniform entropy neighbourhood -/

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


/-- No smallness restriction on derivatives or high moments. The
entropy threshold depends on the prescribed bounds for them. -/
theorem near_equilibrium (hb : PowerAngles b β ν₀ (π/2) l D)
    (h₀ : VerySoft γ₀) (hT : 0 < T) (I U : ℝ) :
    ∃ n : ℕ, ∀ P : ℝ, ∃ M > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ ⦃γ Λ C a L : ℝ⦄ ⦃f : Velocity → ℝ⦄ ⦃w : Velocity⦄
        (hf : Datum f C a L) (hγ : VerySoft γ), γ₀ ≤ γ →
      Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      Fisher.information f ≤ I → moment (2*(n+6)) f ≤ P → (∀ y, f y ≤ U) →
      velocityEntropy f (thermal T w) ≤ η →
      ∃ u, GlobalClassical b γ u ∧ Conclusions b γ f C a L u (particles hf.slice hb.folded hγ) ∧
        ∀ t ≥ 0, ∀ y, u t y ≤ M := by
  obtain ⟨n,h⟩ := near_peak_uniform hb h₀ hT I U
  refine ⟨n,fun P => ?_⟩
  obtain ⟨M,hM,η,hη,hh⟩ := h P
  refine ⟨M,hM,η,hη,?_⟩
  intro γ Λ C a L f w hf hγ hge hg hd hI hP hi he
  refine TerminalBound.global ?_ hf hb hγ hg hd
  intro τ c' C' a' A' L' u hu hu0 y
  exact (hh (w := w) ⟨hge,hγ.2⟩ hg hd hu (by rwa [hu0]) (by rwa [hu0])
    (left_mem_Icc.mpr hu.time) (by rwa [hu0]) (by rwa [hu0]) τ (right_mem_Icc.mpr hu.time) y).le

theorem datum_moment (hf : Datum f C a L) (hn : 0 < n) :
    moment (2*n) f ≤ moment (2*n) (bell C a) := by
  refine integral_mono (weight_int hf.slice (by omega : 0 < 2*n)) (power_bell n hf.decay C) ?_
  exact fun y => mul_le_mul_of_nonneg_left (hf.upper y) (pow_nonneg (bracket_pos y).le _)

theorem datum_information (hf : Datum f C a L) :
    Fisher.information f ≤ L^2 * moment 2 (bell C a) := by
  have hle : Fisher.information f ≤ L^2 * moment 2 f := by
    rw [Fisher.information,moment,← integral_const_mul,← integral_const_mul]
    refine integral_mono ((amplitude_energy_int hf.slice).const_mul _)
      ((weight_int hf.slice (by decide : 0 < 2)).const_mul _) ?_
    intro y
    dsimp only
    rw [amplitude_energy hf.slice,Relaxation.weight]
    have hh := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hf.first y) 2) (hf.density.pos y).le
    linarith only [hh]
  exact hle.trans (mul_le_mul_of_nonneg_left (datum_moment hf (by decide : 0 < 1)) (sq_nonneg _))

/-- With the usual Gaussian and log-derivative constants fixed, small
relative entropy is the only further condition on the initial datum. -/
theorem gaussian_neighbourhood (hb : PowerAngles b β ν₀ (π/2) l D)
    (h₀ : VerySoft γ₀) (hT : 0 < T) (C a L : ℝ) :
    ∃ M > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ ⦃γ Λ : ℝ⦄ ⦃f : Velocity → ℝ⦄ ⦃w : Velocity⦄
        (hf : Datum f C a L) (hγ : VerySoft γ), γ₀ ≤ γ →
      Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      velocityEntropy f (thermal T w) ≤ η →
      ∃ u, GlobalClassical b γ u ∧ Conclusions b γ f C a L u (particles hf.slice hb.folded hγ) ∧
        ∀ t ≥ 0, ∀ y, u t y ≤ M := by
  obtain ⟨n,h⟩ := near_equilibrium hb h₀ hT (L^2 * moment 2 (bell C a)) C
  obtain ⟨M,hM,η,hη,hh⟩ := h (moment (2*(n+6)) (bell C a))
  refine ⟨M,hM,η,hη,?_⟩
  intro γ Λ f w hf hγ hge hg hd he
  exact hh hf hγ hge hg hd (datum_information hf) (datum_moment hf (by omega))
    (fun y => (hf.upper y).trans (bell_cap hf.amplitude.le hf.decay.le y)) he

end Continuation.Damping
end FengWangKac.Boltzmann
