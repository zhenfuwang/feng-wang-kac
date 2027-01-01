import FengWangKac.BoltzmannCriticalBandArc

/-! # A uniform angular estimate for landing in a velocity ball -/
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
namespace CriticalBand
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open LocalMass.Interior

theorem filterArc_mem (b : Angular) (e : Direction) (s d r B : ℝ) (σ : Direction) :
    filterArc b e s d r B σ ∈ Icc 0 (ribbon b e s σ) := by
  rcases em (bend e σ ∈ arc s d r B) with h|h
  · rw [filterArc,indicator_of_mem h,mul_one,ribbon,if_pos h.1]
    exact ⟨b.nonneg _,le_rfl⟩
  rw [filterArc,indicator_of_notMem h,mul_zero]
  exact ⟨le_rfl,ribbon_nn _ _ _ _⟩

theorem filterArc_int (hg : Charges b ν₀ G) (hs : 0 < s) (d r B : ℝ) (e : Direction) :
    Integrable (filterArc b e s d r B) surface := by
  have hm : Measurable (filterArc b e s d r B) :=
    (b.measurable.comp (measurable_dot e)).mul
      ((measurable_const.indicator (arc_meas _ _ _ _)).comp (bend_meas e))
  exact ((ribbon_bound hg e hs).mono hm (fun σ => (filterArc_mem _ _ _ _ _ _ σ).1)
    (fun σ => (filterArc_mem _ _ _ _ _ _ σ).2)).integrable

def hit (b : Angular) (s r : ℝ) (x w v : Velocity) (σ : Direction) :=
  ribbon b (incoming (x,w)) s σ * CapMass.cap r (v-(x-shift (x,w) σ))

theorem hit_nn (b : Angular) (s r : ℝ) (x w v : Velocity) (σ : Direction) :
    0 ≤ hit b s r x w v σ :=
  mul_nonneg (ribbon_nn _ _ _ _) (CapMass.cap_mem _ _).1

theorem hit_le (hr : 0 < r) (b : Angular) (s : ℝ) (x w v : Velocity) (σ : Direction) :
    hit b s r x w v σ ≤ filterArc b (incoming (x,w)) s ‖x-w‖ r ‖x-v‖ σ := by
  by_cases h : bend (incoming (x,w)) σ ∈ Ioc s (2*s)
  · by_cases hz : r ≤ ‖v-(x-shift (x,w) σ)‖
    · rw [hit,CapMass.cap_zero hr hz,mul_zero]
      exact (filterArc_mem _ _ _ _ _ _ σ).1
    have hv : bend (incoming (x,w)) σ ∈ arc s ‖x-w‖ r ‖x-v‖ := by
      refine ⟨h,?_⟩
      change |‖x-v‖-Boltzmann.speed (x,w)*sin (bend (incoming (x,w)) σ / 2)| ≤ r
      rw [← chord]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [sub_right_comm,norm_sub_rev]
      exact le_of_not_ge hz
    rw [hit,filterArc,indicator_of_mem hv,mul_one,ribbon,if_pos h]
    exact mul_le_of_le_one_right (b.nonneg _) (CapMass.cap_mem _ _).2
  rw [hit,ribbon,if_neg h,zero_mul]
  exact (filterArc_mem _ _ _ _ _ _ σ).1

theorem shift_meas (p : Pair) : Measurable (shift p) :=
  measurable_const.smul (measurable_subtype_coe.sub measurable_const)

theorem hit_price (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hs : 0 < s) (hu : 2*s ≤ 1) (hd : 0 < ‖x-w‖) (hr : 0 < r) (v : Velocity) :
    Expected surface (hit b s r x w v) (D*s^(-1-ν₀)*(32*r/‖x-w‖)) := by
  have hm : Measurable (hit b s r x w v) := (ribbon_meas _ _ _).mul
    ((CapMass.probe_cap hr).cont.measurable.comp
      (measurable_const.sub (measurable_const.sub (shift_meas _))))
  exact Expected.mono ⟨filterArc_int hg hs _ _ _ _,filterArc_bound hb hs hu hd hr _ _⟩
    hm (hit_nn _ _ _ _ _ _) (hit_le hr b s x w v)

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
