import FengWangKac.BoltzmannLongMonotone

/-! # Uniform convergence from compact-time convergence and late-time relaxation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

variable {P Q : ℕ → ℝ → ℝ}

def UniformlySmall (P : ℕ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t, 0 ≤ t → P n t ≤ ε

theorem uniform_transfer (hc : ∀ T, 0 ≤ T → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, P n t ≤ ε)
    (hf : ∀ s, 0 ≤ s → Tendsto (fun n => Q n s) atTop (𝓝 (J s)))
    (hj : Tendsto J atTop (𝓝 0)) (he : Tendsto H atTop (𝓝 0))
    (hl : ∀ n, 2 ≤ n → ∀ s, 0 ≤ s → ∀ t, s ≤ t → P n t ≤ K * Q n s + H t) :
    UniformlySmall P := by
  intro ε hε
  have hp := half_pos hε
  have hs := hj.const_mul K
  rw [mul_zero] at hs
  obtain ⟨T,hT⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds hp))
  obtain ⟨s,hs₀,hsT,hsl⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((eventually_ge_atTop T).and (hs.eventually (gt_mem_nhds hp)))).exists
  filter_upwards [eventually_ge_atTop 2,hc s hs₀ ε hε,
    ((hf s hs₀).const_mul K).eventually (gt_mem_nhds hsl)] with n hn hn₀ hn' t ht
  rcases le_total t s with h | h
  · exact hn₀ t ⟨ht,h⟩
  exact (hl n hn s hs₀ t h).trans ((add_le_add hn'.le
    (hT t (hsT.trans h)).le).trans_eq (add_halves ε))

def supremum (P : ℕ → ℝ → ℝ) (n : ℕ) := sSup (P n '' Ici 0)

theorem UniformlySmall.limit (h : UniformlySmall P)
    (hp : ∀ᶠ n in atTop, 0 ≤ P n 0) :
    Tendsto (supremum P) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun y hy => ?_,fun y hy => ?_⟩
  · filter_upwards [hp,h 1 zero_lt_one] with n hn hn'
    apply lt_of_lt_of_le (hy.trans_le hn)
    apply le_csSup _ (mem_image_of_mem _ (mem_Ici.mpr le_rfl))
    exact ⟨1,by rintro _ ⟨t,ht,rfl⟩; exact hn' t ht⟩
  filter_upwards [h (y/2) (half_pos hy)] with n hn
  refine lt_of_le_of_lt (csSup_le (nonempty_Ici.image _) ?_) (half_lt_self hy)
  rintro _ ⟨t,ht,rfl⟩
  exact hn t ht

theorem compact_small (hu : Regular b γ u) (hf : LogSlice (u 0) c C a A L)
    (hb : PowerAngles b β ν₀ θ l D) (hγ : VerySoft γ) (T : ℝ) (ht : 0 ≤ T) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, entropyAt (particles hf hb.folded hγ) u n t ≤ ε := by
  obtain ⟨K,_,hK⟩ := compact_rate hu hf hb hγ ht
  filter_upwards [eventually_ge_atTop 2,(log_vanish K).eventually (Iic_mem_nhds hε)]
    with n hn h t h'
  exact ((hK n hn).pointwise t h').trans h

end LongTime

end FengWangKac.Boltzmann
