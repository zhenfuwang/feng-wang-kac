import FengWangKac.BoltzmannFarDecayRegime
import FengWangKac.BoltzmannMorreyDataBootstrap

/-! # Closing the moment estimate by a first contact argument -/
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
namespace FarDecay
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

def Controlled (q : ℝ → Velocity → ℝ) (T κ U a ε : ℝ) (n : ℕ) :=
  ∀ t ∈ Icc (0:ℝ) T, CapMass.Growth (q t) 0 U κ ∧
    ∀ r ∈ Ioc (0:ℝ) a, Light (q t) r κ ε n

theorem Regime.control (h : Regime b γ ν₀ κ U c₀ N M R a ε₀ V n₁ n₂)
    (hl : S.Limit φ u) (hk : κ ∈ Ico (2:ℝ) 3)
    (hu : LogSolution b γ q₁ T c C a₁ A L) (he : q₁ 0 = f)
    (hi : ∀ r ∈ Ioc (0:ℝ) R, Light f r κ ε₀ n₁)
    (hv : ∀ t ∈ Icc (0:ℝ) T, Background (u t) a U c₀)
    (hε : ε ≤ 1) (hC : Cascade b γ κ U c₀ ε ε₀ ε₁ n n₁)
    (hs : Start κ U M a ε₁ n₁ n₂) (ht : t ∈ Icc (0:ℝ) T)
    (hm' : ∀ s ∈ Icc (0:ℝ) t, Relaxation.moment (2*(n₂+6)) (q₁ s) ≤ M) :
    Controlled q₁ t κ U a ε n := by
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hg (s) (h' : s ∈ Icc (0:ℝ) t) :=
    weaken (hv _ (hsub h')).2 h.base hk.2.le
  have hx (s) (h' : s ∈ Icc (0:ℝ) t) : Light (u s) a κ ε₁ n₁ := by
    have hq := hu.slice _ (hsub h')
    have hj := (Uniform.moment_le hq (by omega : 0 < 2*(n₂+6))
      (by omega : n₂ ≤ 2*(n₂+6))).trans (hm' s h')
    exact hs (hl.density _ h'.1) (hv _ (hsub h')).2
      (BalanceTail.ThermalTail.weighted hq (hl.agreement hu he (hsub h')) hj h.order)
  have hc := hC hl h.size hg (fun _ hr => (hv _ (hsub hr)).1)
    (fun _ hr => hi _ ⟨hr.1,hr.2.trans h.available⟩) hx
  intro s hr
  have heq := hl.agreement hu he (hsub hr)
  exact ⟨CapMass.MorreyData.growth_congr (critical (hg _ hr) h.base hε (hc _ hr)) heq,
    fun _ h' => transfer_light heq (hc _ hr _ h')⟩

theorem Regime.moment_bound (h : Regime b γ ν₀ κ U c₀ N M R a ε₀ V n₁ n₂)
    (hl : S.Limit φ u) (hk : κ ∈ Ico (2:ℝ) 3)
    (hu : LogSolution b γ q₁ T c C a₁ A L) (he : q₁ 0 = f)
    (hi : ∀ r ∈ Ioc (0:ℝ) R, Light f r κ ε₀ n₁)
    (hm : Relaxation.moment (2*(n₂+6)) f ≤ N)
    (hv : ∀ t ∈ Icc (0:ℝ) T, Background (u t) a U c₀) :
    ∀ t ∈ Icc (0:ℝ) T, Relaxation.moment (2*(n₂+6)) (q₁ t) ≤ M := by
  have h₀ : Relaxation.moment (2*(n₂+6)) (q₁ 0) ≤ N := by rwa [he]
  obtain ⟨_,_,_,hε,hC,hs,_⟩ := h.mechanism
  intro t ht
  by_contra! hx
  obtain ⟨r,hr,hr',ht'⟩ := Backward.first_zero
    (((moment_continuous (by omega : 0 < n₂+6) hu).mono (Icc_subset_Icc_right ht.2)).sub
      (continuousOn_const (c := M))) (sub_neg.mpr (h₀.trans_lt h.margin)) (sub_nonneg.mpr hx.le) ht.1
  have h₃ : Relaxation.moment (2*(n₂+6)) (q₁ r) = M := sub_eq_zero.mp hr'
  have h₄ : r ∈ Icc (0:ℝ) T := ⟨hr.1.le,hr.2.trans ht.2⟩
  have h₅ (s) (hs' : s ∈ Icc (0:ℝ) r) : Relaxation.moment (2*(n₂+6)) (q₁ s) ≤ M := by
    rcases hs'.2.eq_or_lt with hsr|hsr
    · exact hsr.symm ▸ h₃.le
    exact (sub_neg.mp (ht' _ ⟨hs'.1,hsr⟩)).le
  have hg := h.control hl hk hu he hi hv hε hC hs h₄ h₅
  exact h₃.not_lt (h.moment hu h₀ r h₄
    (fun s hs' => weaken (hg _ ⟨hs'.1.le,hs'.2.le⟩).1 h.base hk.1))

end FarDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
