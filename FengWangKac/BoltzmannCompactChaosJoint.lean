import FengWangKac.BoltzmannCompactChaosDense

/-! # Convergence with time and particle count varying simultaneously -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.CompactChaos
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Terminal Appendix

variable {idx : ℕ → ℕ}

theorem interior_reference (hP : P.Limit φ u) (hT : 0 < T) (hr : T ≤ R) (hε : 0 < ε) :
    ∃ a d g m L, (∀ t ∈ Icc 0 R, Base (version P φ t) a d) ∧
      RegularSlice g a m L ∧ charge (version P φ T) g < ε := by
  obtain ⟨a,d,hb,hl⟩ := common_interval hP (hT.trans_le hr)
  have hs (j : ℕ) : ContDiff ℝ 2 (P.path (φ j) T) := by
    obtain ⟨_,_,_,_,hk,_⟩ := P.angular (φ j)
    obtain ⟨_,_,_,_,_,hu⟩ := P.regular (φ j) T hT.le
    exact (ClassicalUpgrade.Third.spatial hu (P.kinetic _) hk ⟨hT,le_refl _⟩).1
  have ht : T ∈ Icc 0 R := ⟨hT.le,hr⟩
  obtain ⟨g,m,L,hg,hc⟩ := approximation (hb T ht) hs
    (fun n => hl T ht (φ n)) ((version_limit hP).pointwise T hT.le) hε
  exact ⟨a,d,g,m,L,hb,hg,hc⟩

theorem variation (hP : P.Limit φ u) (hT : 0 ≤ T)
    (ht : ∀ n, 0 ≤ times n) (hl : Tendsto times atTop (𝓝 T)) :
    Tendsto (fun n => velocityL1 (u (times n)) (u T)) atTop (𝓝 0) := by
  have hh := ((hl.sub_const T).abs).const_mul P.modulus
  rw [sub_self,abs_zero,mul_zero] at hh
  exact squeeze_zero (fun n => velocityL1_nonneg _ _) (fun n => hP.lipschitz (ht n) hT) hh

theorem joint_from (hP : P.Limit φ u) (hf : Datum f C a L) (hb : b.Folded)
    (hγ : VerySoft γ)
    (hT : 0 < T) (ht : ∀ n, 0 ≤ times n) (hl : Tendsto times atTop (𝓝 T))
    (hi : Tendsto idx atTop atTop) (hε : 0 < ε)
    (hd : ∀ a m L g, RegularSlice g a m L → charge (version P φ T) g < ε →
      ∃ s ≥ (0:ℝ), (∀ᶠ n in atTop, s ≤ times n) ∧
        Point (particles hf.slice hb hγ) (version P φ) s ∧
        2 * (velocityEntropy (version P φ s) g + (T-s)*Terminal.drift m L b) +
          log (∫ v, g v ^ 2 / version P φ T v) < ε) :
    ∀ᶠ n in atTop, entropyAt (particles hf.slice hb hγ) (version P φ) (idx n) (times n) < ε := by
  obtain ⟨a',d,g,m,L',hu,hg,hc⟩ := interior_reference hP hT (lt_add_one _).le hε
  let w := version P φ
  have hw := version_limit hP
  have hv := hu T ⟨hT.le,(lt_add_one T).le⟩
  obtain ⟨s,hs,hs₀,hp,hk⟩ := hd _ _ _ _ hg hc
  have he := (frozen hP hf hb hγ hs hp hg.density hg.bounds).comp hi
  let J := ∫ v, g v ^ 2 / w T v
  have hj : 0 < J := (enclosed hv hg).sq_pos (hv.min hg.floor)
  have hlog := (((variation hw hT.le ht hl).const_mul ((L'/d)^2)).const_add J).log
    (by simpa only [mul_zero,add_zero] using hj.ne')
  have h' := ((he.add ((hl.sub_const s).mul_const (Terminal.drift m L' b))).const_mul 2).add hlog
  simp only [mul_zero,add_zero] at h'
  filter_upwards [hi.eventually (eventually_ge_atTop 2),hs₀,
    hl.eventually (gt_mem_nhds (lt_add_one T)),h'.eventually (gt_mem_nhds hk)] with n hn hs' ht' hn'
  have hx := hu (times n) ⟨ht n,ht'.le⟩
  have hF := (law hf.slice hb hγ hn (ht n)).entropy_reference hf.amplitude hf.decay
    hg.density hg.bounds
  have hh := (product_switch hx hg (by omega : 0 < idx n) hF).2
  refine hh.trans_lt (lt_of_le_of_lt ?_ hn')
  exact add_le_add (mul_le_mul_of_nonneg_left (entropy_growth hf.slice hb hγ hg hn hs hs')
    zero_le_two) (log_le_log ((enclosed hx hg).sq_pos (hx.min hg.floor))
      (quotient_change hx hv hg))

theorem joint_pos (hP : P.Limit φ u) (hf : Datum f C a L) (hb : b.Folded)
    (hγ : VerySoft γ) (hd : DenseTimes (particles hf.slice hb hγ) (version P φ))
    (hT : 0 < T) (ht : ∀ n, 0 ≤ times n) (hl : Tendsto times atTop (𝓝 T))
    (hi : Tendsto idx atTop atTop) (hε : 0 < ε) :
    ∀ᶠ n in atTop, entropyAt (particles hf.slice hb hγ) (version P φ) (idx n) (times n) < ε := by
  apply joint_from hP hf hb hγ hT ht hl hi hε
  intro _ _ _ _ hg hc
  obtain ⟨s,hs,hp,hk⟩ := select (version_limit hP) hd hT hg hc
  exact ⟨s,hs.1.le,(hl.eventually (lt_mem_nhds hs.2)).mono fun _ h => h.le,hp,hk⟩

end Continuation.CompactChaos
end FengWangKac.Boltzmann
