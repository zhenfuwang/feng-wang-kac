import FengWangKac.BoltzmannSpherePartition

/-! # Convex chain rule for a time primitive with an integrable rate -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}
variable {scale : ℕ → ℝ} {seq' : ℕ → Velocity → ℝ}

namespace Primitive

theorem convex_chain {g z w F : ℝ → ℝ}
    (hT : 0 ≤ T) (hg : IntervalIntegrable g volume 0 T)
    (he : ∀ t ∈ Icc 0 T, z t = z 0 + ∫ s in (0:ℝ)..t, g s)
    (hc : ContinuousOn w (Icc 0 T))
    (ht : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, w a * (z b-z a) ≤ F b-F a) :
    F T - F 0 = ∫ s in (0:ℝ)..T, w s * g s := by
  have hi := hg.continuousOn_mul (by rwa [uIcc_of_le hT] : ContinuousOn w (uIcc 0 T))
  let f := fun x => F x - ∫ s in (0:ℝ)..x, w s * g s
  have hbound (ε : ℝ) (hε : 0 < ε) :
      |f T - f 0| ≤ ε * ∫ s in (0:ℝ)..T, |g s| := by
    obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff_le.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε hε
    rw [← intervalIntegral.integral_const_mul]
    refine integral_partition hδ hT f ?_ (hg.abs.const_mul ε)
    intro a b ha hab hb hw
    have ha' : a ∈ Icc 0 T := ⟨ha,hab.le.trans hb⟩
    have hb' : b ∈ Icc 0 T := ⟨ha.trans hab.le,hb⟩
    have herr {c : ℝ} (h : c ∈ Icc a b) := integral_slope_error ha hab.le hb hw hg hi he hd h
    have hsub := intervalIntegral.integral_interval_sub_left
      (subinterval hi le_rfl hb'.1 hb) (subinterval hi le_rfl ha ha'.2)
    apply abs_le.mpr
    unfold f
    constructor
    · linarith only [hsub,ht a ha' b hb',(abs_le.mp (herr (left_mem_Icc.mpr hab.le))).1]
    linarith only [hsub,ht b hb' a ha',(abs_le.mp (herr (right_mem_Icc.mpr hab.le))).2]
  have hpos : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim := hpos.mul_const (∫ s in (0:ℝ)..T, |g s|)
  rw [zero_mul] at hlim
  have hzero := ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun _ h => hbound _ h)
  have heq := sub_eq_zero.mp (abs_nonpos_iff.mp hzero)
  simp only [f,intervalIntegral.integral_same,sub_zero] at heq
  exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp heq).trans (add_comm _ _))

end Primitive

end HardRelaxation

end FengWangKac.Boltzmann
