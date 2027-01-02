import FengWangKac.BoltzmannMassWindowsFirst

/-! # At a singular time every sufficiently high critical level persists -/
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
namespace MassWindows
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed
open MixedDensity FisherRate RibbonPatch Superlevel
open RadialPressure (MassTest)

open LocalFisher LossWindow Appendix.Regularized

def Pulse (u : ℝ → Velocity → ℝ) (s T κ ν d a K : ℝ) :=
  ∃ r ∈ Ioc (0:ℝ) a, ∃ t ≤ T, s ≤ t-d*r^ν/K ∧
    (∀ z ∈ Icc (t-d*r^ν/K) t, ∀ R ≥ 2*r, CapMass.path u R z ≤ K*R^κ) ∧
    (∀ z ∈ Ioo (t-d*r^ν/K) t, K*r^κ/2 < CapMass.path u r z)

theorem duration (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) :
    ∃ d > (0:ℝ), ∀ T > (0:ℝ), ¬ Partial.LocallyBounded u T →
      ∀ s ∈ Ico (0:ℝ) T, ∀ a > (0:ℝ), ∀ᶠ K in atTop, Pulse u s T (-γ-ν₀) ν₀ d a K := by
  let κ := -γ-ν₀
  have he : κ = -(γ+ν₀) := by unfold κ; ring
  have hk : 0 < κ := by linarith
  have hν := hb.exponent.1
  have hu : ν₀ < 1 := by linarith [S.soft.1]
  obtain ⟨G,hg⟩ := LocalMass.charges hb hu
  let C := FreeCone.speed γ G κ (ν₀/12)
  have hC : 0 < C := FreeCone.speed_pos S.soft (one_pos.trans_le hg.size) (by positivity) κ
  let d := min (1/2/C) (2^ν₀-1)
  have hpow : 1 < (2:ℝ)^ν₀ := Real.one_lt_rpow (by norm_num) hν
  have hd : 0 < d := lt_min (by positivity) (sub_pos.mpr hpow)
  have hd' := (le_div_iff₀ hC).mp (min_le_left (1/2/C) (2^ν₀-1))
  have hd'' : 1+d ≤ 2^ν₀ := by unfold d; linarith [min_le_right (1/2/C) (2^ν₀-1)]
  refine ⟨d,hd,?_⟩
  intro T _ hn s hs a ha
  obtain ⟨τ,hst,ht⟩ := exists_between hs.2
  obtain ⟨b₀,⟨hm,ha'⟩,hh⟩ := (((show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioc (0:ℝ) a from Ioc_mem_nhdsGT ha).and
    (small_cost hν (sub_pos.mpr hst) (1+d))).and
    (small_cost one_pos one_pos (16^6))).exists
  rw [Real.rpow_one] at hh
  filter_upwards [eventually_ge_atTop (1/b₀^κ),eventually_ge_atTop (1:ℝ)] with K hK₀ hK
  have hu₀ := witness hl hb hc ⟨hs.1.trans hst.le,ht⟩ hn hK
  obtain ⟨r,hr,hall⟩ := select hu₀ (fun _ hv => small hl hk hm.1 hK₀ hv)
  have hr' := (small hl hk hm.1 hK₀ hr).le
  obtain ⟨hr,t,ht,h₀,hv⟩ := hr
  let s₀ := t-d*r^ν₀/K
  have hs' : τ-(1+d)*r^ν₀ ≤ s₀ := by
    unfold s₀
    linarith [ht.1,div_le_self (by positivity : 0 ≤ d*r^ν₀) hK]
  have hs₀ : s ≤ s₀ := by
    apply le_trans _ hs'
    linarith [(mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hr' hν.le)
      (by positivity : 0 ≤ 1+d)).trans ha']
  have hw : ∀ z ∈ Icc s₀ t, ∀ R ≥ 2*r, CapMass.path u R z ≤ K*R^κ := by
    intro z hz R hR
    have h₂ := mul_le_mul_of_nonneg_right hd'' (by positivity : 0 ≤ r^ν₀)
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le] at h₂
    exact le_of_not_gt fun hh' => hall R hR ⟨by linarith,z,
      ⟨(sub_le_sub_left (h₂.trans (Real.rpow_le_rpow (by positivity) hR hν.le)) _).trans
        (hs'.trans hz.1),hz.2.trans ht.2⟩,(hs.1.trans hs₀).trans hz.1,hh'⟩
  exact ⟨r,⟨hr,hr'.trans hm.2⟩,t,ht.2,hs₀,hw,
    persist hl hb hg hu hr he hk (by linarith) hK (hs.1.trans hs₀) hw
      hd' (sub_sub_cancel _ _) hv⟩

end MassWindows
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
