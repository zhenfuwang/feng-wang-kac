import FengWangKac.BoltzmannAppendixWindow

/-! # The full integrated equation up to and including the limiting stopping time -/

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

open Decay

def extended (flows : ℕ → ℝ → Velocity → ℝ) (stops : ℕ → ℝ) (n : ℕ) :=
  freeze (flows n) (stops n)

def Converges (flows : ℕ → ℝ → Velocity → ℝ) (stops : ℕ → ℝ)
    (u : ℝ → Velocity → ℝ) :=
  ∀ t v, Tendsto (fun n => extended flows stops n t v) atTop (𝓝 (u t v))

theorem Converges.before (h : Converges flows stops u) (hl : Tendsto stops atTop (𝓝 τ))
    (hr : r ∈ Ioo 0 τ) (v : Velocity) :
    Tendsto (fun n => flows n r v) atTop (𝓝 (u r v)) := by
  refine (h r v).congr' ?_
  filter_upwards [hl.eventually (lt_mem_nhds hr.2)] with n hn
  exact congrFun (freeze_eq _ (show r ∈ Icc 0 (stops n) from ⟨hr.1.le,le_of_lt hn⟩)) v

theorem Converges.slice (h : Converges flows stops u)
    (hw : ∀ n, Window (rates n) (flows n) (stops n) c C a A L) (t : ℝ) :
    LogSlice (u t) c C a A L :=
  slice_limit (seq := fun n => extended flows stops n t) (fun n => (hw n).frozen_slice t) (h t)

theorem Converges.time_integral (h : Converges flows stops u) (hl : Tendsto stops atTop (𝓝 τ))
    (hw : ∀ n, Window (rates n) (flows n) (stops n) c C a A L)
    (hk : RateLimit b γ rates) (hb : b.Folded) (hγ : VerySoft γ)
    (ht : t ∈ Icc 0 τ) (v : Velocity) :
    IntervalIntegrable (fun r => softQ b γ (u r) v) volume 0 t ∧
    Tendsto (fun n => ∫ r in (0:ℝ)..min t (stops n),
      collision (rates n) (flows n r) (flows n r) v) atTop
        (𝓝 (∫ r in (0:ℝ)..t, softQ b γ (u r) v)) := by
  refine moving_integral (F := fun n r => collision (rates n) (flows n r) (flows n r) v)
    (fun n => (hw n).time) ht.1 hl ht.2 (fun n => (hw n).integrable v)
    (timePrice_nonneg b γ C a L) (fun n r hr =>
      collision_cap ((hw n).slice r (Ioc_subset_Icc_self hr)) hb hγ (hk.below n) v) ?_
  intro r hr
  have ht' := hk.soft hb hγ (seq := fun n => extended flows stops n r)
    (fun n => (hw n).frozen_slice r) (h r) v
  refine ht'.congr' ?_
  filter_upwards [hl.eventually (lt_mem_nhds (hr.2.trans_le ht.2))] with n hn
  simp only [extended,freeze_eq _ (show r ∈ Icc 0 (stops n) from ⟨hr.1.le,le_of_lt hn⟩)]

theorem Converges.solution (h : Converges flows stops u) (hl : Tendsto stops atTop (𝓝 τ))
    (hw : ∀ n, Window (rates n) (flows n) (stops n) c C a A L)
    (hk : RateLimit b γ rates) (hb : b.Folded) (hγ : VerySoft γ) :
    LogSolution b γ u τ c C a A L := by
  have ht := ge_of_tendsto hl (Eventually.of_forall fun n => (hw n).time)
  refine ⟨ht,fun t _ => h.slice hw t,
    fun v => (h.time_integral hl hw hk hb hγ (right_mem_Icc.mpr ht) v).1,
    fun v t hu => ?_⟩
  have hi := (h.time_integral hl hw hk hb hγ hu v).2
  refine tendsto_nhds_unique (h t v) (((h 0 v).add hi).congr' (Eventually.of_forall fun n => ?_))
  have hn := (hw n).time
  have ht' : min t (stops n) ∈ Icc 0 (stops n) := ⟨le_min hu.1 hn,min_le_right _ _⟩
  simp only [extended,freeze,max_eq_left hu.1,max_self,min_eq_right hn,min_comm (stops n) t]
  exact ((hw n).equation v _ ht').symm

end Appendix

end FengWangKac.Boltzmann
