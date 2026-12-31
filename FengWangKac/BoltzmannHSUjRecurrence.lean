import FengWangKac.BoltzmannHSUjFast
import FengWangKac.BoltzmannHSUjSelection
import FengWangKac.BoltzmannHSLkUniform

/-! # Combining the slow and fast velocity regions on the critical line -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
namespace Late
open Critical
variable {γ₀ γ₁ γ₂ : ℝ}

def Moderate (b : Angular) (γ ν₀ : ℝ) : Prop :=
  ∀ K B : ℝ, ∃ α > (0:ℝ), ∃ M > (0:ℝ), ∃ P > (0:ℝ),
    ∀ ⦃c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄,
      LogSlice f c C a A L → Expected volume (Relaxation.weight 2 f) K →
      Expected volume (fun w => f w^3) B → Fisher.information f ≤ K →
      ∀ v, (∀ w, f w ≤ f v) → M ≤ f v → bracket v ≤ (f v)^α →
      softQ b γ f v ≤ (P * Fisher.Center.diss b γ f - 1) * (f v)^(1+3*ν₀/4)

theorem combined (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (he : γ+ν₀ = -2) (h : Moderate b γ ν₀) (K B : ℝ) :
    ∃ n : ℕ, 0 < n ∧ ∀ K' : ℝ, ∃ M > (0:ℝ), ∃ P > (0:ℝ),
      ∀ ⦃c C a A L⦄ ⦃f : Velocity → ℝ⦄,
        LogSlice f c C a A L → Expected volume (Relaxation.weight 2 f) K →
        Expected volume (fun w => f w^3) B → Fisher.information f ≤ K →
        Expected volume (Relaxation.weight n f) K' → Drift b γ (3*ν₀/4) M P f := by
  obtain ⟨α,hα,M,hM,P,hP,hp⟩ := h K B
  obtain ⟨n,hn,hq⟩ := fast hb hγ he hα K B
  refine ⟨n,hn,fun K' => ?_⟩
  obtain ⟨N,_,hn'⟩ := hq K'
  refine ⟨max M N,hM.trans_le (le_max_left _ _),P,hP,?_⟩
  intro c C a A L f hf hk hb hi hm v hv hh
  rcases le_total (bracket v) ((f v)^α) with hu|hu
  · exact hp hf hk hb hi v hv ((le_max_left _ _).trans hh) hu
  have hl := hn' hf hk hb hm v hv ((le_max_right _ _).trans hh) hu
  have hg := Fisher.Center.diss_nonneg b γ hf.density
  have hy := hf.density.pos v
  exact hl.trans (by linarith only [show 0 ≤ P*Fisher.Center.diss b γ f*(f v)^(1+3*ν₀/4) by positivity])

theorem recurrence (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (he : γ+ν₀ = -2) (h : Moderate b γ ν₀)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (f : Velocity → ℝ) :
    ∃ M > (0:ℝ), ∃ r > (0:ℝ), ∀ ⦃c C a A L T⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      LogSolution b γ u T c C a A L → u 0 = f →
      ∀ τ ≥ 0, τ+r ≤ T → ∃ s ∈ Ioc τ T, ∀ w, u s w ≤ M := by
  let I := Fisher.information f
  let K := max (moment 2 f) I
  obtain ⟨n,hn,hc⟩ := combined hb hγ he h K (Fisher.cubicCap f)
  obtain ⟨K',_,hk'⟩ := Uniform.moments hb hγ n I (moment (2*(n+6)) f)
  obtain ⟨M,hM,P,hP,hp⟩ := hc K'
  have hα : 0 < 3*ν₀/4 := by linarith [hb.exponent.1]
  refine ⟨M,hM,_,width_pos hα hM hP f,?_⟩
  intro c C a A L T u hu h₀ τ hτ hT
  subst f
  refine selection hu hb hγ hg hd hα hM hP ?_ hτ hT
  intro t ht
  have hf := hu.slice t ht
  have hk : Expected volume (Relaxation.weight 2 (u t)) K := by
    exact ⟨Relaxation.weight_int hf (by decide : 0 < 2),
      (energy_conserved hf hu.initial (LongTime.moments hu hb.folded hγ ht)).le.trans
        (le_max_left _ _)⟩
  have hi := Fisher.regular_antitone hu hb hγ hg hd (left_mem_Icc.mpr hu.time) ht ht.1
  exact hp hf hk (Fisher.regular_cubic hu hb hγ hg hd ht) (hi.trans (le_max_right _ _))
    ⟨weight_int hf hn,hk' ⟨le_rfl,hγ.2⟩ hg hd hu le_rfl le_rfl t ht⟩

end Late
end Continuation
end FengWangKac.Boltzmann
