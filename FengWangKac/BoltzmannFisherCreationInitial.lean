import FengWangKac.BoltzmannFisherCreationWeighted
import FengWangKac.BoltzmannHSEpFloor

/-! # Fisher creation from initial moments and a propagated cubic bound -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace FisherCreation
open Fisher.LocalCap
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
variable {χ₀ s₀ C₀ A₀ γ₄ γ₅ d₁ e₁ N₀ N₁ V₀ L₀ M₀ I₀ G₀ J₀ : ℝ}
variable {m₁ m₂ m₃ j₀ j₁ : ℕ}
open Fisher
variable {c₀ a₀ C₁ A₁ C₂ A₂ I₁ I₂ E₀ E₁ χ₁ τ₁ T₁ α₁ p₁ ρ₁ δ₁ d₂ G₁ : ℝ}
variable {F : ℝ → ℝ}

theorem initial (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (j : ℕ) :
    ∃ n : ℕ, ∀ c₀ A₀ B : ℝ, 0 < c₀ → 0 < A₀ → 0 < B →
      ∀ N : ℝ, ∀ t > (0:ℝ), ∃ P > (0:ℝ),
    ∀ ⦃γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      γ ∈ Icc γ₀ (-2) → SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u T c C a A L → T ∈ Icc t 1 →
      (∀ v, bell c₀ A₀ v ≤ u 0 v) → moment (2*(n+6)) (u 0) ≤ N →
      (∀ r ∈ Icc 0 T, Expected volume (fun v => u r v^3) B) →
      PowerWeight.info j (u T) ≤ P ∧ moment (2*(j+6)) (u T) ≤ P := by
  obtain ⟨i,hi,hw⟩ := weighted h₀ hb hν j
  let n := max i j
  refine ⟨n,?_⟩
  intro c₀ A₀ B hc ha hB N t ht
  obtain ⟨K,hK,hk⟩ := Uniform.from_cubic h₀ n B N
  let d := Spread.basePrice b B*(1+A₀)+1
  have hd : 0 < d := by
    have := Spread.basePrice_nonneg b hB.le
    unfold d
    positivity
  have hx : 0 < |N|+K := by positivity
  obtain ⟨P,hP,hp⟩ := hw _ A₀ _ (Decay.amplitude_pos hc d 1) ha hx t ht
  refine ⟨max P (|N|+K),hP.trans_le (le_max_left _ _),?_⟩
  intro γ Λ T c C a A L u hγ hg hs hu hT hl hn h₃
  have hsoft : VerySoft γ := ⟨h₀.1.trans_le hγ.1,hγ.2⟩
  have h₂ := (Uniform.moment_le hu.initial (by omega : 0 < 2*(n+6))
    (by omega : 2 ≤ 2*(n+6))).trans hn
  have hm (r) (hr : r ∈ Icc 0 T) {p : ℕ} (h : p ≤ 2*(n+6)) : moment p (u r) ≤ |N|+K :=
    (Uniform.moment_le (hu.slice _ hr) (by omega : 0 < 2*(n+6)) h).trans
      ((hk hb.folded hγ hu h₂ h₃ r hr).trans (add_le_add (hn.trans (le_abs_self _)) le_rfl))
  refine ⟨le_trans (hp hγ hg hs hu hT.2 ?_ (fun r hr => hm r hr (by unfold n; omega)) hT.1)
    (le_max_left _ _),(hm T (right_mem_Icc.mpr hu.time) (by unfold n; omega)).trans
    (le_max_right _ _)⟩
  intro r hr v
  exact (mul_le_mul_of_nonneg_right (Decay.amplitude_mono hc.le hd.le (hr.2.trans hT.2))
    (exp_pos _).le).trans (compare_floor hu hb hsoft h₃ hc ha hl (lt_add_one _) hr v)

end FisherCreation
end FengWangKac.Boltzmann.Continuation.Partial
