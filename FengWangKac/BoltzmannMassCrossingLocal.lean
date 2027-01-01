import FengWangKac.BoltzmannMassCrossingChoice

/-! # Closure of the quadratic bound and uniform smoothing without a density norm -/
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

theorem moments (hb : b.Folded) (h₀ : VerySoft γ₀) (hU : 1 ≤ U) (n : ℕ) (N : ℝ) :
    ∃ M > (0:ℝ), ∀ ⦃γ : ℝ⦄, VerySoft γ → γ₀ ≤ γ → MomentControl b γ (2*U) N M n := by
  obtain ⟨K,hK,h⟩ := SpatialMoment.from_growth h₀ n (by linarith : 1 ≤ 2*U) N
  refine ⟨|N|+K+1,by positivity,?_⟩
  intro γ hγ hg T c C a A L q hq hi t ht hcuts
  have h₂ := (Uniform.moment_le hq.initial (by omega : 0 < 2*(n+6))
    (by omega : 2 ≤ 2*(n+6))).trans hi
  have h₁ := h hb ⟨hg,hγ.2⟩ hq h₂ t ht hcuts
  linarith only [h₁,hi,le_abs_self N]

theorem Setup.local_from (h : Setup b γ₀ γ ν₀ κ U c₀ A₀ M a ε₀ V T₀ n₁)
    (hl : S.Limit φ u) (hu : LogSolution b γ q₁ T c C a₁ A L)
    (he : q₁ 0 = f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hlarge : CapMass.Growth f 0 (U-1) κ)
    (hsmall₀ : ∀ r ∈ Ioc (0:ℝ) a, Light f r κ ε₀ n₁)
    (hsource : ∀ t ∈ Icc (0:ℝ) T,
      (∀ s ∈ Icc (0:ℝ) t, CapMass.Growth (u s) 0 (2*U) 2) →
      ∀ s ∈ Icc (0:ℝ) t, Reservoir (u s) (stock b U c₀ A₀))
    (ht' : T ≤ T₀)
    (hm : MomentControl b γ (2*U) N M n₁)
    (hN : Relaxation.moment (2*(n₁+6)) f ≤ N) :
    (∀ s ∈ Icc (0:ℝ) T, CapMass.Growth (q₁ s) 0 U κ ∧
      Relaxation.moment (2*(n₁+6)) (q₁ s) ≤ M) ∧
    ∀ s ∈ Ioc (0:ℝ) T, ∀ v, q₁ s v ≤ SharpCooling.upper ν₀ κ V s := by
  have hU : 1 ≤ U := by linarith only [h.coefficient]
  have hN₀ : Relaxation.moment (2*(n₁+6)) (q₁ 0) ≤ N := by rwa [he]
  have h₁ (t) (ht : t ∈ Icc (0:ℝ) T)
      (hg : ∀ s ∈ Icc (0:ℝ) t, CapMass.Growth (u s) 0 (2*U) 2)
      (s) (hs : s ∈ Icc (0:ℝ) t) : Relaxation.moment (2*(n₁+6)) (q₁ s) ≤ M := by
    have hsub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    refine (hm hu hN₀ s (hsub hs) ?_).le
    intro z hz
    have hz' : z ∈ Icc (0:ℝ) t := ⟨hz.1.le,hz.2.le.trans hs.2⟩
    exact CapMass.MorreyData.growth_congr (hg _ hz') (hl.agreement hu he (hsub hz'))
  have h₂ (t) (ht₁ : t ∈ Icc (0:ℝ) T)
      (hg : ∀ s ∈ Icc (0:ℝ) t, CapMass.Growth (u s) 0 (2*U) 2) :=
    h.control_from hl (restrict_solution hu ht₁) he hb hlarge hsmall₀ (hsource _ ht₁ hg)
      (ht₁.2.trans ht') hg
      (fun s hs => by
        have hs' : s ∈ Icc (0:ℝ) T := ⟨hs.1,hs.2.trans ht₁.2⟩
        have hv := hu.slice s hs'
        exact BalanceTail.ThermalTail.weighted hv (hl.agreement hu he hs')
          ((Uniform.moment_le hv (by omega : 0 < 2*(n₁+6)) (by omega : n₁+1 ≤ 2*(n₁+6))).trans
            (h₁ _ ht₁ hg _ hs)) (by omega))
  have hstart : CapMass.Growth f 0 U 2 := by
    intro r hr ha hu'
    exact (weaken hlarge (by linarith only [h.coefficient]) h.critical.1 _ hr ha hu').trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity))
  have h₃ := bootstrap hl hu he hU hstart (fun t ht₁ hg =>
    weaken ((h₂ t ht₁ hg).1 t (right_mem_Icc.mpr ht₁.1)) hU h.critical.1)
  have h₄ : ∀ s ∈ Icc (0:ℝ) T, CapMass.Growth (u s) 0 (2*U) 2 :=
    fun s hs r hr ha hu' => (h₃ _ hs _ hr ha hu').trans
      (mul_le_mul_of_nonneg_right (by linarith : U ≤ 2*U) (by positivity))
  have hlast := right_mem_Icc.mpr hu.time
  obtain ⟨hh,hcool⟩ := h₂ T hlast h₄
  exact ⟨fun s hs => ⟨CapMass.MorreyData.growth_congr (hh _ hs) (hl.agreement hu he hs),
    h₁ T hlast h₄ _ hs⟩,hcool⟩

theorem Setup.local_bounds (h : Setup b γ₀ γ ν₀ κ U c₀ A₀ M a ε₀ V T₀ n₁)
    (hl : S.Limit φ u) (hu : LogSolution b γ q₁ T c C a₁ A L)
    (he : q₁ 0 = f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hi : Input f U c₀ A₀ a ε₀ κ n₁) (ht : T ≤ 1) (ht' : T ≤ T₀)
    (hm : MomentControl b γ (2*U) N M n₁)
    (hN : Relaxation.moment (2*(n₁+6)) f ≤ N) :
    (∀ s ∈ Icc (0:ℝ) T, CapMass.Growth (q₁ s) 0 U κ ∧
      Relaxation.moment (2*(n₁+6)) (q₁ s) ≤ M ∧
      ∀ v, bell (baseline b U c₀ A₀) A₀ v ≤ q₁ s v) ∧
    ∀ s ∈ Ioc (0:ℝ) T, ∀ v, q₁ s v ≤ SharpCooling.upper ν₀ κ V s := by
  have hU : 1 ≤ U := by linarith only [h.coefficient]
  have hres (t) (ht₁ : t ∈ Icc (0:ℝ) T)
      (hg : ∀ s ∈ Icc (0:ℝ) t, CapMass.Growth (u s) 0 (2*U) 2)
      (s) (hs : s ∈ Icc (0:ℝ) t) : Reservoir (u s) (stock b U c₀ A₀) := by
    have hf := lower hl (restrict_solution hu ht₁) he hU hb h.amplitude h.exponent
      hi.floor (ht₁.2.trans ht) hg
    refine portion ?_ h.amplitude h.exponent
    filter_upwards [hl.agreement hu he (Icc_subset_Icc_right ht₁.2 hs)] with v hv
    exact (hf s hs v).trans_eq hv.symm
  obtain ⟨hh,hcool⟩ := h.local_from hl hu he hb hi.large hi.small hres ht' hm hN
  have h₂ (s) (hs : s ∈ Icc (0:ℝ) T) : CapMass.Growth (u s) 0 (2*U) 2 := by
    have h₁ := CapMass.MorreyData.growth_congr (hh s hs).1 (hl.agreement hu he hs).symm
    exact fun r hr ha hu' => (weaken h₁ hU h.critical.1 r hr ha hu').trans
      (mul_le_mul_of_nonneg_right (by linarith : U ≤ 2*U) (by positivity))
  exact ⟨fun s hs => ⟨(hh s hs).1,(hh s hs).2,
    lower hl hu he hU hb h.amplitude h.exponent hi.floor ht h₂ _ hs⟩,hcool⟩

end MassCrossing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
