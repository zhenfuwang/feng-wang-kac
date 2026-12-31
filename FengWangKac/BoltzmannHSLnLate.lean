import FengWangKac.BoltzmannHSLnGap

/-! # Uniform entropy relaxation on the regularizing family and its weak limit -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



namespace Scheme

variable (S : Scheme b γ f)

include S in
theorem heat : 0 < LongTime.heat f := by
  obtain ⟨_,_,_,_,_,h⟩ := S.slice 0 (le_refl 0)
  rw [S.initial] at h
  exact heat_pos h

theorem larger (n : ℕ) (x : ℝ) : b x ≤ S.law n x := by
  rw [S.adds n x]
  exact le_add_of_nonneg_right (mul_nonneg (S.range n).1.le (S.extra.nonneg _))

theorem controlled :
    ∃ M > (0:ℝ), ∀ n, ∀ t ≥ 0, Controlled (S.path n t) (equilibriumDensity f)
      (1 + Fisher.information f) (Fisher.cubicCap f) M := by
  obtain ⟨M,hM,h⟩ := S.moments 4
  refine ⟨M,hM,?_⟩
  intro n t ht
  have hc := LongTime.conserved (S.regular n) (S.first_law n).folded (S.kinetic n) t ht
  rw [S.initial] at hc
  obtain ⟨_,_,_,_,_,hf⟩ := S.slice n ht
  exact ⟨S.slice n ht,hc,S.translates n ht,S.cubic n ht,Relaxation.weight_int hf (by decide),
    h n t ht⟩

theorem relaxation (hb : PowerAngles b β ν₀ (π/2) l D) (hε : 0 < ε) :
    ∃ T > (0:ℝ), ∀ n, ∀ t ≥ T,
      velocityEntropy (S.path n t) (equilibriumDensity f) < ε := by
  obtain ⟨M,_,hM⟩ := S.controlled
  obtain ⟨T,hT,h⟩ := stopped_relaxation hb S.heat (bulk f) (1 + Fisher.information f)
    (Fisher.cubicCap f) M (velocityEntropy f (equilibriumDensity f)) hε
  refine ⟨T,hT,?_⟩
  intro n t ht
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n t (hT.le.trans ht)
  exact h (S.first_law n).folded (S.larger n) (S.kinetic n) hu
    (fun s hs => hM n s hs.1) (by rw [S.initial];exact le_rfl) ht

namespace Limit

variable {S : Scheme b γ f} (h : S.Limit φ u)
include h

theorem thermal_limit (hb : PowerAngles b β ν₀ (π/2) l D) :
    Tendsto (fun t => velocityEntropy (u t) (equilibriumDensity f)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro ε hε
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact hε.trans_le (h.nonnegative ht S.heat _)
  intro ε hε
  obtain ⟨T,hT,hl⟩ := S.relaxation hb (half_pos hε)
  filter_upwards [eventually_ge_atTop T] with t ht
  exact (le_of_tendsto' (h.relative (hT.le.trans ht) S.heat (bulk f)).2
    (fun n => (hl (φ n) t ht).le)).trans_lt (half_lt_self hε)

theorem relaxes (hb : PowerAngles b β ν₀ (π/2) l D) : Relaxes u (equilibriumDensity f) := by
  have he := h.thermal_limit hb
  have hv := (he.const_mul 2).sqrt
  rw [mul_zero,sqrt_zero] at hv
  refine ⟨he,squeeze_zero' (Eventually.of_forall fun _ => velocityL1_nonneg _ _) ?_ hv⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact h.pinsker ht S.heat _

end Limit
end Scheme

theorem global_relaxation (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ + ν₀ ≤ -2) :
    ∃ u, DissipativeSolution b γ f u ∧ Relaxes u (equilibriumDensity f) := by
  obtain ⟨S⟩ := scheme_exists hf hb hγ hg hd hc
  obtain ⟨φ,u,h⟩ := S.limit_exists
  exact ⟨u,h.dissipative,h.relaxes hb⟩

end Continuation.Viscosity
end FengWangKac.Boltzmann
