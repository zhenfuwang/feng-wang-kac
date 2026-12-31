import FengWangKac.BoltzmannHSEbwOrder

/-! # A positive additive Hölder increment depending only on the singularity exponent -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical
structure Plan (ν₀ : ℝ) where
  k : ℝ
  a : ℝ
  d : ℝ
  ξ : ℝ
  e : ℝ
  gain : ℝ
  positive : 0 < ν₀
  below : ν₀ < 1/2
  first : 0 < k
  angular : k < a
  distant : a < d
  short : ξ < 1-ν₀
  suppress : k*ν₀ < e
  raise : 0 < gain
  near : 1/2+gain+e < 1-ν₀-5*d
  frozen : 1/2+gain+e < ξ-5*a
  radial : 1/2+gain+e < ξ-d
  local_increment : gain+e < a*ν₀
  reserve : gain+e < k*(ν₀+1/2)

def plan (hν : 0 < ν₀) (hu : ν₀ < 1/2) : Plan ν₀ := by
  let k := (1/2-ν₀)/100
  have hk : 0 < k := by unfold k; linarith
  have hh := mul_lt_mul_of_pos_left hu hk
  have hn := mul_pos hk hν
  refine ⟨k,4*k,8*k,3/4-ν₀/2,3*(k*ν₀)/2,k*ν₀/4,hν,hu,hk,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals unfold k at *
  all_goals linarith

namespace Plan
variable (Δ : Plan ν₀)

def band (r : ℝ) := r^(-Δ.k)
def split (r : ℝ) := r^(-Δ.a)
def range (r : ℝ) := r^(-Δ.d)
def wait (r : ℝ) := r^(-Δ.e)

theorem apos : 0 < Δ.a := Δ.first.trans Δ.angular
theorem dpos : 0 < Δ.d := Δ.apos.trans Δ.distant
theorem epos : 0 < Δ.e := (mul_pos Δ.first Δ.positive).trans Δ.suppress
theorem wide : Δ.ξ > 1/2 := by linarith [Δ.apos,Δ.frozen,Δ.epos,Δ.raise]
theorem xi : 0 < Δ.ξ := by linarith [Δ.wide]
theorem small : Δ.d < 1/2 := by linarith [Δ.near,Δ.positive,Δ.epos,Δ.raise]
theorem time : Δ.gain+Δ.e < ν₀ := by
  exact Δ.local_increment.trans
    (mul_lt_of_lt_one_left Δ.positive (by linarith [Δ.small,Δ.distant]))

theorem separated :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Separation (Δ.band r) (Δ.split r) (Δ.range r) r := by
  have hK : ∀ᶠ r in 𝓝[>] (0:ℝ), 1 ≤ Δ.band r :=
    (negative_large Δ.first).eventually (eventually_ge_atTop 1)
  have hA : LowerOrder (fun r => 4*Δ.band r) (-Δ.a) :=
    ((Power.const 4).mul (Power.base (-Δ.k))).small (by linarith [Δ.angular])
  have hL : LowerOrder (fun r => 16*Δ.split r) (-Δ.d) :=
    ((Power.const 16).mul (Power.base (-Δ.a))).small (by linarith [Δ.distant])
  have hu : LowerOrder (fun r => 32*Δ.range r*r) (1/2) :=
    (((Power.const 32).mul (Power.base (-Δ.d))).mul Power.linear).small (by linarith [Δ.small])
  filter_upwards [hK,hA.unit,hL.unit,hu.unit,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (by norm_num : (0:ℝ) < 1))]
      with r hk hA hL hu hr hr'
  rw [← Real.sqrt_eq_rpow] at hu
  exact ⟨hk,hA,hL,hu,Real.sqrt_le_one.mpr hr',hr⟩

theorem wait_short (hs : t < s) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a ≥ s, t ≤ a-Δ.wait r*r^ν₀ := by
  have ht : 0 < ν₀-Δ.e := by linarith [Δ.time,Δ.raise]
  filter_upwards [small_cost ht (sub_pos.mpr hs) 1,self_mem_nhdsWithin] with r he hr
  intro a ha
  rw [one_mul] at he
  rw [wait,← Real.rpow_add (mem_Ioi.mp hr),show -Δ.e+ν₀ = ν₀-Δ.e by ring]
  linarith

end Plan

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
