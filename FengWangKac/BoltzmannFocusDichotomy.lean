import FengWangKac.BoltzmannFocusBalls

/-! # An inverse potential dichotomy at the first possible singular time -/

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

open Partial Partial.Smoothing Terminal

def Diverges (f : Velocity → ℝ) (κ : ℝ) : Prop :=
  ∀ B : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ x, B < pressure f r κ x

def Bounded (f : Velocity → ℝ) (κ : ℝ) : Prop :=
  ∃ B ≥ (0:ℝ), ∀ r > (0:ℝ), Budget f r κ B

theorem split (hf : Density f) (hk : 0 < κ) : Diverges f κ ∨ Bounded f κ := by
  by_cases h : Bounded f κ
  · exact Or.inr h
  left
  intro B
  unfold Bounded at h
  push_neg at h
  obtain ⟨a,ha,h'⟩ := h (max B 0) (le_max_right _ _)
  filter_upwards [Ioc_mem_nhdsGT ha] with r hr
  by_contra! hh
  exact h' (increase hf hk hr.1 hr.2 (fun x => (hh x).trans (le_max_left _ _)))

def Escape (f : Velocity → ℝ) (κ : ℝ) (n : ℕ) : Prop :=
  ∃ ε > (0:ℝ), ∀ X ≥ (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ x, X < ‖x‖ ∧
    ε*r^κ < (1+‖x‖)^n * sample (CapMass.cap r) f x

theorem escape (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hk : 2 ≤ κ) (he : κ = -(γ+ν₀)) (ht : 0 < T)
    (hw : Bounded (u T) κ) (h : ¬ Trace (u T) κ n) :
    Escape (u T) κ n := by
  obtain ⟨B,hB,hb'⟩ := hw
  unfold Trace at h
  push_neg at h
  obtain ⟨ε,hε,h⟩ := h B hB
  refine ⟨ε,hε,fun X hX => ?_⟩
  obtain ⟨a,ha,h'⟩ := interior hl hb hk he ht hB hX (by positivity : 0 < ε/(1+X)^n)
  filter_upwards [Ioc_mem_nhdsGT (lt_min ha zero_lt_one)] with r hr
  have hr' := hr.1
  have hm := h r ⟨hr',hr.2.trans (min_le_right _ _)⟩ (hb' _ hr')
  unfold Light at hm
  push_neg at hm
  obtain ⟨x,hx⟩ := hm
  refine ⟨x,?_,hx⟩
  by_contra! hh
  have h₁ := h' T le_rfl r ⟨hr',hr.2.trans (min_le_left _ _)⟩ (hb' _ hr') x hh
  refine hx.not_ge ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_)
  rw [← mul_assoc,← mul_div_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr'.le _)
  rw [div_le_iff₀ (by positivity : 0 < (1+X)^n),mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hε.le

theorem dichotomy (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (he : κ = -(γ+ν₀)) (hκ : 2 ≤ κ)
    (ht : FiniteLife b γ f T) :
    Diverges (u T) κ ∨ (Bounded (u T) κ ∧ ∃ n : ℕ, 0 < n ∧ Escape (u T) κ n) := by
  rcases split (hl.density _ ht.1.le) (by linarith : 0 < κ) with h|h
  · exact Or.inl h
  obtain ⟨n,hn,h₁⟩ := CapMass.critical_obstruction hl hf hb hg hd he hκ ht
  exact Or.inr ⟨h,n,hn,escape hl hb hκ he ht.1 h h₁⟩

end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
