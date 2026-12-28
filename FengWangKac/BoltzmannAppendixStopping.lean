import FengWangKac.BoltzmannAppendixStrong

/-! # Persistence of first contact under convergence of the stopping times -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ} {P : Velocity →L[ℝ] ℝ}

theorem Converges.initial (h : Converges flows stops u)
    (hw : ∀ n, Window (rates n) (flows n) (stops n) c C a A L)
    (hi : ∀ v, Tendsto (fun n => flows n 0 v) atTop (𝓝 (f v))) : u 0 = f := by
  funext v
  refine tendsto_nhds_unique (h 0 v) ((hi v).congr' (Eventually.of_forall fun n => ?_))
  exact congrFun (freeze_eq _ (left_mem_Icc.mpr (hw n).time)).symm v

theorem Converges.endpoint (h : Converges flows stops u)
    (hw : ∀ n, Window (rates n) (flows n) (stops n) c C a A L)
    (hk : RateLimit b γ rates) (hb : b.Folded) (hγ : VerySoft γ)
    (hl : Tendsto stops atTop (𝓝 τ)) (ht : 0 ≤ τ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v, |flows n (stops n) v-u τ v| ≤ ε := by
  have hm : Tendsto (fun n => timePrice b γ C a L * |stops n-τ|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero,mul_zero] using
      (hl.sub_const τ).abs.const_mul (timePrice b γ C a L)
  filter_upwards [h.uniform hw hk hb hγ τ (half_pos he),
    hm.eventually (gt_mem_nhds (half_pos he))] with n hn h₁ v
  have hd := (hw n).frozen_time hb hγ (hk.below n) τ (stops n) v
  rw [freeze_eq _ (right_mem_Icc.mpr (hw n).time)] at hd
  refine (abs_sub_le _ (extended flows stops n τ v) _).trans ?_
  exact (add_le_add (hd.trans (le_of_lt h₁)) (hn _ (right_mem_Icc.mpr ht) v)).trans_eq (add_halves ε)

theorem Converges.reaches (h : Converges flows stops u)
    (hw : ∀ n, Window (rates n) (flows n) (stops n) c C a A L)
    (hk : RateLimit b γ rates) (hb : b.Folded) (hγ : VerySoft γ)
    (hl : Tendsto stops atTop (𝓝 τ)) (hc : ∀ n, stops n < T → Reaches (flows n (stops n)) B)
    (ht : τ < T) : Reaches (u τ) B := by
  have hp := ge_of_tendsto hl (Eventually.of_forall fun n => (hw n).time)
  intro ε he
  obtain ⟨n,hn,hT⟩ := ((h.endpoint hw hk hb hγ hl hp (half_pos he)).and
    (hl.eventually (gt_mem_nhds ht))).exists
  obtain ⟨v,hv⟩ := hc n hT _ (half_pos he)
  exact ⟨v,by linarith only [hv,(abs_le.mp (hn v)).2]⟩

/-- A sequence of stopped approximations with common spatial estimates. -/
def Scheme (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (T B c C a A L : ℝ) : Prop :=
  ∃ (rates : ℕ → Rate) (flows : ℕ → ℝ → Velocity → ℝ) (stops : ℕ → ℝ),
    RateLimit b γ rates ∧
    (∀ n, Window (rates n) (flows n) (stops n) c C a A L) ∧
    (∀ n, stops n ≤ T) ∧ (∀ n, stops n < T → Reaches (flows n (stops n)) B) ∧
    (∀ v, Tendsto (fun n => flows n 0 v) atTop (𝓝 (f v)))

end Appendix

end FengWangKac.Boltzmann
