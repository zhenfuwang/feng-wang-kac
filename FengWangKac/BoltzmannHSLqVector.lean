import FengWangKac.BoltzmannHSLqHilbert

/-! # Square-integrable vector fields and tests against their weak limits -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



abbrev Field {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) := Lp Velocity 2 μ

def vec (μ : Measure Ω) (V : Ω → Velocity) : Field μ := by
  classical
  exact if h : MemLp V 2 μ then h.toLp V else 0

theorem vec_eq (h : MemLp V 2 μ) : vec μ V = h.toLp V := by
  classical
  rw [vec,dif_pos h]

theorem vec_ae (h : MemLp V 2 μ) : ⇑(vec μ V) =ᵐ[μ] V := by
  rw [vec_eq h]
  exact h.coeFn_toLp

theorem vec_recover (V : Field μ) : vec μ V = V :=
  Lp.ext (vec_ae (Lp.memLp V))

theorem vec_inner (hV : MemLp V 2 μ) (hW : MemLp W 2 μ) :
    ⟪vec μ V,vec μ W⟫_ℝ = ∫ x, ⟪V x,W x⟫_ℝ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [vec_ae hV,vec_ae hW] with x hv hw
  rw [hv,hw]

theorem vec_square (hV : MemLp V 2 μ) :
    ‖vec μ V‖^2 = ∫ x, ‖V x‖^2 ∂μ := by
  simp_rw [← real_inner_self_eq_norm_sq]
  exact vec_inner hV hV

theorem vec_sub (hV : MemLp V 2 μ) (hW : MemLp W 2 μ) :
    vec μ (V-W) = vec μ V - vec μ W := by
  rw [vec_eq (hV.sub hW),vec_eq hV,vec_eq hW]
  exact hV.toLp_sub hW

theorem vec_add (hV : MemLp V 2 μ) (hW : MemLp W 2 μ) :
    vec μ (V+W) = vec μ V + vec μ W := by
  rw [vec_eq (hV.add hW),vec_eq hV,vec_eq hW]
  exact hV.toLp_add hW

theorem vec_smul (c : ℝ) (hV : MemLp V 2 μ) :
    vec μ (c • V) = c • vec μ V := by
  rw [vec_eq (hV.const_smul c),vec_eq hV]
  exact MemLp.toLp_const_smul c hV

structure Weak (μ : Measure Ω) (𝒰 : Ultrafilter ℕ)
    (Vs : ℕ → Ω → Velocity) (V : Ω → Velocity) : Prop where
  mem : ∀ n, MemLp (Vs n) 2 μ
  limit : MemLp V 2 μ
  bound : ∃ C : ℝ, ∀ n, ‖vec μ (Vs n)‖ ≤ C
  tends : Hilbert.Converges 𝒰 (fun n => vec μ (Vs n)) (vec μ V)

namespace Weak

theorem extract (𝒰 : Ultrafilter ℕ) (hm : ∀ n, MemLp (Vs n) 2 μ)
    (h : ∀ n, (∫ x, ‖Vs n x‖^2 ∂μ) ≤ C) :
    ∃ V, Measurable V ∧ Weak μ 𝒰 Vs V := by
  have hb (n) : ‖vec μ (Vs n)‖ ≤ √C :=
    Real.le_sqrt_of_sq_le (by rw [vec_square (hm n)];exact h n)
  obtain ⟨v,hv⟩ := Hilbert.compact 𝒰 hb
  exact ⟨v,(Lp.stronglyMeasurable v).measurable,hm,Lp.memLp v,⟨_,hb⟩,by
    rw [vec_recover];exact hv⟩

theorem test (h : Weak μ 𝒰 Vs V) (hW : MemLp W 2 μ) :
    Tendsto (fun n => ∫ x, ⟪Vs n x,W x⟫_ℝ ∂μ) (𝒰 : Filter ℕ)
      (𝓝 (∫ x, ⟪V x,W x⟫_ℝ ∂μ)) := by
  simp_rw [← vec_inner h.limit hW,fun n => (vec_inner (h.mem n) hW).symm]
  exact h.tends _

theorem lower (h : Weak μ 𝒰 Vs V)
    (hc : ∀ᶠ n in (𝒰 : Filter ℕ), (∫ x, ‖Vs n x‖^2 ∂μ) ≤ C) :
    (∫ x, ‖V x‖^2 ∂μ) ≤ C := by
  rw [← vec_square h.limit]
  apply h.tends.bound
  filter_upwards [hc] with n hn
  exact (vec_square (h.mem _)).trans_le hn

end Weak

end Continuation.Viscosity
end FengWangKac.Boltzmann
