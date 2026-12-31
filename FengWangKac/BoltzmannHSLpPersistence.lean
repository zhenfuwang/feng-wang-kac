import FengWangKac.BoltzmannHSLpBackward

/-! # Persistence of high maxima on a preceding time interval -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Decay

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



theorem inverse_shift (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hα : 0 < α) (hP : 0 < P)
    (hd : ∀ t ∈ Icc 0 T, ∀ v, (∀ w, u t w ≤ u t v) →
      softQ b γ (u t) v ≤ P * (u t v)^(1+α)) (hs : s ∈ Icc 0 T)
    (hi : ∀ w, u s w ≤ M) (v : Velocity) :
    M^(-α) ≤ (u T v)^(-α) + α*(P+1/2)*(T-s) := by
  have h₀ : ∀ w, translateTime u s 0 w ≤ M := by simpa [translateTime]
  have hh := inverse_ceiling (shifted_log hu hs) hb hγ hα hP h₀
    (fun t ht => hd (s+t) (Icc_subset_Icc hs.1 le_rfl (add_time ht))) v
  simpa only [translateTime,add_sub_cancel] using hh

def window (α P M : ℝ) := M^(-α) / (2*(α*(P+1/2)))

theorem window_pos (hα : 0 < α) (hP : 0 < P) (hM : 0 < M) :
    0 < window α P M := by unfold window; positivity

theorem window_limit (hα : 0 < α) (P : ℝ) :
    Tendsto (window α P) atTop (𝓝 0) := by
  simpa only [window,zero_div] using (tendsto_rpow_neg_atTop hα).div_const (2*(α*(P+1/2)))

theorem window_lower (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hα : 0 < α) (hP : 0 < P)
    (hd : ∀ t ∈ Icc 0 T, ∀ v, (∀ w, u t w ≤ u t v) →
      softQ b γ (u t) v ≤ P * (u t v)^(1+α))
    (hv : (u T v)^(-α) < M^(-α)/2) (hs : s ∈ Icc 0 T)
    (hi : ∀ w, u s w ≤ M) : window α P M < T-s := by
  rw [window,div_lt_iff₀ (by positivity)]
  linarith only [hv,inverse_shift hu hb hγ hα hP hd hs hi v]

theorem persistence (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hα : 0 < α) (hP : 0 < P)
    (hd : ∀ t ∈ Icc 0 T, ∀ v, (∀ w, u t w ≤ u t v) →
      softQ b γ (u t) v ≤ P * (u t v)^(1+α))
    (hv : (u T v)^(-α) < M^(-α)/2) (hi : ∀ w, u 0 w ≤ M) :
    window α P M < T ∧ ∀ s ∈ Icc (T-window α P M) T, ∃ w, M < u s w := by
  have ht := window_lower hu hb hγ hα hP hd hv (left_mem_Icc.mpr hu.time) hi
  rw [sub_zero] at ht
  refine ⟨ht,?_⟩
  intro s hs
  by_contra! ha
  exact (window_lower hu hb hγ hα hP hd hv
    (Icc_subset_Icc (sub_nonneg.mpr ht.le) le_rfl hs) ha).not_ge (sub_le_comm.mp hs.1)

end Continuation.Viscosity
end FengWangKac.Boltzmann
