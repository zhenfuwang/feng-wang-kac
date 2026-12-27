import FengWangKac.BoltzmannStaticWitness

/-! # Static obstruction to an entropy plus inverse-particle bound -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Packets.Static
open JointEntropyPair Sharp Sharp.Rosenthal Sums Matching

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R α r s t d δ ε : ℝ}
variable {f g : Velocity → ℝ} {μ : Measure Velocity} {H P Q : Set Velocity}
variable {V : Configuration n} {S U : Set (Configuration n)} {F G : Configuration n → ℝ}
variable {p : Pair} {E : Set Pair} {J : Pair → ℝ} {σ : Direction} {x : Attempt n}

theorem diverges (hf : LogSlice f c C a A B) (hd : Data (velocityLaw f))
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) :
    Diverges b γ f (fun j => size (scale j)) (fun j => testDensity C a (scale j) f) := by
  obtain ⟨α,M,hα,_,hs⟩ := hd
  intro X
  have ht := size_growth hγ (strength_pos hb γ hα)
  filter_upwards [hs,scale_top.eventually (uniform_production (M := M) hf hb hγ hα),
    (ht.comp scale_top).eventually (eventually_ge_atTop X)] with j hj he hx W hw k
  exact le_trans hx (mul_le_mul_of_nonneg_left (he hj W hw k) (Nat.cast_nonneg _))

theorem obstruction (hf : LogSlice f c C a A B) (hd : Data (velocityLaw f))
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) :
    Counterexample b γ f :=
  ⟨tailLevel C a,tailLevel_pos hf.bounds.upper_pos hf.bounds.decay,
    fun j => size (scale j),size_top.comp scale_top,
    fun j => testDensity C a (scale j) f,fun j => witness hf hb hγ (scale_one j),
    diverges hf hd hb hγ⟩

end Packets.Static

namespace Packets

variable {b : Angular} {β : ℝ → ℝ} {γ ν₀ l D c C L : ℝ} {f : Velocity → ℝ}

/-- Section 15. The particle density at each scale is independent of the kernel
cutoff. Its total relative entropy is at most log 4 for every scale. -/
theorem Example.static (h : Example f c C L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) :
    Static.Counterexample b γ f :=
  Static.obstruction h.slice h.data hb hγ

theorem static_obstruction :
    ∃ f : SchwartzMap Velocity ℝ, ∃ c C L : ℝ, Example f c C L ∧
      ∀ (b : Angular) (β : ℝ → ℝ) (ν γ l D : ℝ),
        PowerAngles b β ν (π/2) l D → VerySoft γ → Static.Counterexample b γ f := by
  obtain ⟨f,c,C,L,h⟩ := example_exists
  exact ⟨f,c,C,L,h,fun _ _ _ _ _ _ hb hγ => h.static hb hγ⟩

end Packets

end FengWangKac.Boltzmann
