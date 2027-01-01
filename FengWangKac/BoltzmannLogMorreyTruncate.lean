import FengWangKac.BoltzmannLogMorreyRefinement
import FengWangKac.BoltzmannCapMassClassical

/-! # Uniform truncation of pressure on a compact classical interval -/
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

theorem below (hf : Density f) (hk : 0 < κ) (hu : κ < 3)
    (hX : 1 ≤ X) (hg : CapMass.Growth f 0 X 3)
    (ha : 0 < a) (he : invCost (128*X) 3 κ * a^(3-κ) ≤ 1/2) (hr : 0 < r) (x : Velocity) :
    pressure f r κ x ≤ 1/2 + pressure f a κ x := by
  rcases le_total a r with h|h
  · exact (CriticalBand.decreasing hf hk ha h x).trans
      (le_add_of_nonneg_left (by norm_num))
  have h₁ : CapMass.Growth f r X 3 := fun _ h _ => hg _ h h.le
  have h₂ := (h₁.ball hf hX (hk.trans hu) x).truncated hf (by linarith) hk hu hr h
  rw [pressure,← integral_add_compl measurableSet_closedBall (cut_int hf hk hr x)]
  refine add_le_add (h₂.le.trans he) ?_
  refine le_trans (le_of_eq ?_) (setIntegral_le_integral (s := (closedBall x a)ᶜ)
    (cut_int hf hk ha x) (ae_of_all _ (cut_nn hf x κ a)))
  refine setIntegral_congr_fun measurableSet_closedBall.compl ?_
  intro v hv
  rw [mem_compl_iff,mem_closedBall,dist_eq_norm,not_le] at hv
  rw [Interior.cut,Interior.cut,max_eq_right hv.le,max_eq_right (h.trans hv.le)]

theorem uniform_cut (hl : S.Limit φ u) (hk : 0 < κ) (hu : κ < 3)
    (hq : LogSolution b γ q₀ T c C a A L) (he : q₀ 0 = f) :
    ∃ r > (0:ℝ), ∀ t ∈ Icc (0:ℝ) T, ∀ s > (0:ℝ), ∀ x,
      pressure (u t) s κ x ≤ 1/2 + pressure (u t) r κ x := by
  let X := max (π*4/3*C) 1
  have hX : 1 ≤ X := le_max_right _ _
  obtain ⟨r,hr,h⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
    (small_cost (sub_pos.mpr hu) (by norm_num : (0:ℝ) < 1/2) (invCost (128*X) 3 κ))).exists
  refine ⟨r,hr.1,fun t ht s hs x => ?_⟩
  have hf := hl.density _ ht.1
  have hb := (hq.slice t ht).bounds
  have hg := CapMass.of_bounded hf ((hl.agreement hq he ht).mono fun v hv =>
    hv.trans_le (hb.upper_const v)) hb.upper_pos.le le_rfl
  exact below hf hk hu hX (fun z hz h₁ h₂ => (hg z hz h₁ h₂).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) hr.1 h hs x

end LogMorrey
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
