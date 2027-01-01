import FengWangKac.BoltzmannFisherCreationEstimate

/-! # Extracting a positive-time slice with polynomial Fisher control -/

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

open UniformScore

theorem cheap_slice (hu : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hT : 0 < T) (hi : information (u (T/2)) ≤ I) :
    ∃ s ∈ Icc (T/2) T, Center.diss b γ (u s) ≤ 4*I/T := by
  have h₁ := half_pos hT
  have h₂ := half_le_self hT.le
  have hc := (Center.diss_continuous hu hb.folded hγ).mono (Icc_subset_Icc_left h₁.le)
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h₂) hc
  refine ⟨s,hs,(le_div_iff₀ hT).mpr ?_⟩
  have hl := intervalIntegral.integral_mono_on (μ := volume) h₂
    (intervalIntegrable_const (c := Center.diss b γ (u s))) (hc.intervalIntegrable_of_Icc h₂)
    (fun r hr => hm hr)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hl
  linarith only [hl,hi,Center.integrated hu hb hγ hg hd h₁.le h₂ le_rfl,
    Weighted.information_nonnegative (u T)]

theorem selection (hb : PowerAngles b β ν₀ (π/2) l D) (j : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∀ c₀ A₀ B : ℝ, 0 < c₀ → 0 < A₀ → 0 < B →
      ∀ t > (0:ℝ), ∃ K > (0:ℝ),
    ∀ ⦃γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      VerySoft γ → SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u T c C a A L → T ≤ 1 →
      (∀ t ∈ Icc 0 T, ∀ v, bell c₀ A₀ v ≤ u t v) →
      (∀ t ∈ Icc 0 T, moment n (u t) ≤ B) →
      t ≤ T → ∃ s ∈ Icc (T/2) T, PowerWeight.info j (u s) ≤ K := by
  obtain ⟨i,hi,he⟩ := estimate hb
  obtain ⟨k,hk⟩ := UniformScore.interpolation j hb
  refine ⟨max i k,hi.trans_le (le_max_left _ _),?_⟩
  intro c₀ A₀ B hc ha hB t ht
  obtain ⟨G,hG,hg⟩ := he c₀ A₀ B hc ha hB
  obtain ⟨Y,hY,hy⟩ := hk hc ha zero_lt_one
  let I := G/(t/2)^(8/ν₀)
  have hI : 0 < I := by unfold I; positivity
  refine ⟨4*I/t + Y*B,by positivity,?_⟩
  intro γ Λ T c C a A L u hγ hg' hd hu hT hl hm ht'
  have hx := ht.trans_le ht'
  have h₀ : T/2 ∈ Icc (0:ℝ) T := ⟨(half_pos hx).le,half_le_self hx.le⟩
  have h₁ (s) (hs : s ∈ Icc 0 T) {n : ℕ} (hn : n ≤ max i k) : moment n (u s) ≤ B :=
    (Uniform.moment_le (hu.slice _ hs) (hi.trans_le (le_max_left _ _)) hn).trans (hm s hs)
  have h₂ := hg hγ hg' hd hu hT hl (fun s hs => h₁ s hs (le_max_left _ _)) _ h₀
  have hν := hb.exponent.1
  have h₃ : information (u (T/2)) ≤ I := by
    refine (le_div_iff₀' (by positivity : 0 < (t/2)^(8/ν₀))).mpr (le_trans ?_ h₂)
    have := Weighted.information_nonnegative (u (T/2))
    gcongr
  obtain ⟨s,hs,hs'⟩ := cheap_slice hu hb hγ hg' hd hx h₃
  have hz : s ∈ Icc (0:ℝ) T := ⟨h₀.1.trans hs.1,hs.2⟩
  refine ⟨s,hs,(hy (hu.slice _ hz) (hl _ hz) hγ).trans ?_⟩
  rw [one_mul]
  exact add_le_add (hs'.trans (by gcongr))
    (mul_le_mul_of_nonneg_left (h₁ s hz (le_max_right _ _)) hY)

end FisherCreation
end FengWangKac.Boltzmann.Continuation.Partial
