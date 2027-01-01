import FengWangKac.BoltzmannLogMorreyWindow
import FengWangKac.BoltzmannMorreyDataWaiting

/-! # Bounding the inverse potential at all radii after a single smoothing step -/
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
namespace LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}

open CriticalBand

def AllCuts (f : Velocity → ℝ) (κ B : ℝ) := ∀ r > (0:ℝ), Budget f r κ B

theorem AllCuts.mass (h : AllCuts f κ B) (hf : Density f) (hk : 0 < κ)
    (hB : 1 ≤ B) : Mass f κ B := by
  refine ⟨hf,hB,fun r hr x => ?_⟩
  have hp := h r hr x
  rw [pressure_eq hf hk hr,Real.rpow_neg hr.le,← div_eq_mul_inv] at hp
  exact (div_le_iff₀ (by positivity : 0 < r^κ)).mp
    ((le_add_of_nonneg_right (integral_nonneg (CapMass.outer_nonneg hf x κ r))).trans hp)

theorem AllCuts.quadratic (h : AllCuts f κ B) (hf : Density f) (hk : 2 ≤ κ)
    (hB : 1 ≤ B) : CapMass.Growth f 0 B 2 := by
  intro r hr _ hu
  exact CapMass.peak_le fun x =>
    ((h.mass hf (by linarith) hB).cap hr x).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hu hk)
        (zero_le_one.trans hB))

def improved (P j κ : ℝ) := 128 + CapMass.total P j κ

theorem improve (hf : Density f) (hk : 0 < κ) (hj : κ < j) (ha : 0 < a)
    (hc : CapMass.Control f κ a P ε n)
    (hh : ∀ ρ ∈ Ioc (0:ℝ) 1, CapMass.Scale f a κ j ρ) : AllCuts f κ (improved P j κ) := by
  have h (r) (hr : r ∈ Ioc (0:ℝ) a) (x : Velocity) : pressure f r κ x ≤ improved P j κ := by
    have hd : r/a ∈ Ioc (0:ℝ) 1 := ⟨div_pos hr.1 ha,(div_le_one ha).mpr hr.2⟩
    have hs : CapMass.Scales f a κ j (r/a) :=
      fun _ h => hh _ ⟨hd.1.trans_le h.1,h.2⟩
    have he := hs.potential hf hc hk hj ha hd (mul_div_cancel₀ r ha.ne').le x
    have h₁ := hh _ hd
    rw [CapMass.Scale,mul_div_cancel₀ _ ha.ne'] at h₁
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 hj.le) (by positivity : 0 ≤ a^κ))
    rw [← Real.mul_rpow ha.le hd.1.le,mul_div_cancel₀ _ ha.ne'] at h₂
    rw [pressure_eq hf hk hr.1,improved]
    refine add_le_add ?_ he.le
    have h₃ := (CapMass.peak_ball hf hr.1 x).trans (mul_le_mul_of_nonneg_left h₂
      (by norm_num : (0:ℝ) ≤ 128))
    rwa [Real.rpow_neg hr.1.le,← div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos hr.1 _)]
  intro r hr x
  rcases le_total r a with ht|ht
  · exact h _ ⟨hr,ht⟩ x
  exact (decreasing hf hk ha ht x).trans (h a ⟨ha,le_rfl⟩ x)

end LogMorrey
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
