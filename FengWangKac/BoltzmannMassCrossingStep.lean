import FengWangKac.BoltzmannKineticBandChaos
import FengWangKac.BoltzmannSpatialStartVariation
import FengWangKac.BoltzmannWindowMassGlobal

/-! # Uniform extension of a strict quadratic cap estimate along a given classical path -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace MassCrossing
open KineticBand
open FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}
variable {w₀ : Tuning κ ν₀}
open SharpCooling Partial CriticalStability
variable {j₀ : ℕ} {k₀ : ℝ}
variable {κ₀ κ₁ κ₂ κ₃ γ₂ γ₃ U₃ N₄ d₆ M₂ J₂ η₁ : ℝ} {w₁ : Tuning κ₀ ν₀}
variable {a₄ V₂ U₄ s₂ R₁ Y₃ N₅ κ₄ : ℝ} {n₆ n₇ : ℕ}
open Appendix.Regularized

theorem extension (hl : S.Limit φ u) (hu : LogSolution b γ q₁ T c C a A L)
    (he : q₁ 0 = f) (hU : 1 ≤ U) :
    ∃ δ > (0:ℝ), ∀ s ∈ Icc (0:ℝ) T, CapMass.Growth (u s) 0 U 2 →
      ∀ t ∈ Icc s T, t ≤ s+δ → CapMass.Growth (u t) 0 (2*U) 2 := by
  have hC := hu.initial.bounds.upper_pos
  let Z := π*4/3*C
  let a₀ := 1/Z
  have hZ : 0 < Z := by unfold Z; positivity
  have ha : 0 < a₀ := by unfold a₀; positivity
  have h₀ := S.modulus_pos
  refine ⟨a₀^2/S.modulus,by positivity,?_⟩
  intro s hs hg t ht ht' r hr _ hr'
  have ht₀ := hs.1.trans ht.1
  rcases le_total r a₀ with h|h
  · have hv : ∀ᵐ v, u t v ≤ C := by
      filter_upwards [hl.agreement hu he ⟨ht₀,ht.2⟩] with v hv
      exact hv.trans_le ((hu.slice _ ⟨ht₀,ht.2⟩).bounds.upper_const v)
    have hd := hl.density _ ht₀
    refine CapMass.peak_le fun x => (CapMass.sample_ball hd hr x).trans
      ((WindowMass.height hd hv hr x).trans ?_)
    rw [Real.rpow_ofNat]
    change Z*r^3 ≤ _
    have hz := (le_div_iff₀' hZ).mp h
    linarith only [mul_le_mul_of_nonneg_right (hz.trans (by linarith only [hU] : 1 ≤ 2*U))
      (sq_nonneg r)]
  have h₁ := (CapMass.path_change hl hr hr' ht₀ hs.1).trans (hl.lipschitz ht₀ hs.1)
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at h₁
  have h₂ : S.modulus*(t-s) ≤ a₀^2 := (le_div_iff₀' h₀).mp (by linarith only [ht'])
  have h₃ := hg r hr hr.le hr'
  unfold CapMass.path at h₁
  rw [Real.rpow_ofNat] at h₃ ⊢
  linarith only [h₁,h₂,h₃,pow_le_pow_left₀ ha.le h 2,
    le_mul_of_one_le_left (sq_nonneg r) hU]

theorem bootstrap (hl : S.Limit φ u) (hu : LogSolution b γ q₁ T c C a A L)
    (he : q₁ 0 = f) (hU : 1 ≤ U) (hi : CapMass.Growth f 0 U 2)
    (hh : ∀ t ∈ Icc (0:ℝ) T, (∀ s ∈ Icc (0:ℝ) t, CapMass.Growth (u s) 0 (2*U) 2) →
      CapMass.Growth (u t) 0 U 2) :
    ∀ t ∈ Icc (0:ℝ) T, CapMass.Growth (u t) 0 U 2 := by
  obtain ⟨δ,hδ,h⟩ := extension hl hu he hU
  have step (n : ℕ) : ∀ t ∈ Icc (0:ℝ) T, t ≤ n*δ → CapMass.Growth (u t) 0 U 2 := by
    induction n with
    | zero =>
      intro t ht h'
      rw [Nat.cast_zero,zero_mul] at h'
      rwa [le_antisymm h' ht.1,hl.initial]
    | succ n ih =>
      intro t ht h'
      rw [Nat.cast_succ,add_mul,one_mul] at h'
      rcases le_total t (n*δ) with ht'|ht'
      · exact ih t ht ht'
      have hn : (n:ℝ)*δ ∈ Icc (0:ℝ) T := ⟨by positivity,ht'.trans ht.2⟩
      apply hh t ht
      intro s hs
      have hs' := hs.2.trans ht.2
      rcases le_total s (n*δ) with h₁|h₁
      · exact h s ⟨hs.1,hs'⟩ (ih s ⟨hs.1,hs'⟩ h₁) s ⟨le_rfl,hs'⟩ (by linarith)
      exact h _ hn (ih _ hn le_rfl) s ⟨h₁,hs'⟩ (hs.2.trans h')
  obtain ⟨n,hn⟩ := exists_nat_gt (T/δ)
  exact fun t ht => step n t ht (ht.2.trans ((div_lt_iff₀ hδ).mp hn).le)

end MassCrossing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
