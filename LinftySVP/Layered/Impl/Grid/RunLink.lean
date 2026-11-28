import LinftySVP.Layered.Impl.Grid.Link
import LinftySVP.Layered.Impl.Prime.Branch

namespace LinftySVP.Layered.Main.Impl.Grid.RunLink
open Algorithm Structured Kit
open Classical

def returning {a b : Text} {pre : Memory → Prop} (h : Link.Equiv a b) (c : Returning ctl (lowered a) pre) :
    Returning ctl (lowered b) pre where
  law := c.law
  bound := c.bound
  within := c.within
  running := c.running
  return_pc s hs z hz := (c.return_pc s hs z hz).trans (congrArg (s.pc+·) h.size)
  correct P s fuel hs live place bound := c.correct P s fuel hs live ((h s.pc).symm ▸ place) bound

def text {α w t m K μ read post} {t' : Text} (h : Link.Equiv t t')
    (c : @Prime.Execution α w t m K μ read post) : Prime.Execution w t' m K μ read post where
  exec := returning h c.exec
  bounded := c.bounded
  after := c.after
  distribution := c.distribution
  time L s hs live place z hz := c.time L s hs live (h.size ▸ place) z hz
  «prefix» L P s hs live place atL cells width hc hw :=
    c.prefix L P s hs live ((h s.pc).symm ▸ place) (h.size ▸ atL) cells width hc hw

def model {α w t m K μ ν read post} (e : μ=ν) (c : @Prime.Execution α w t m K μ read post) :
    Prime.Execution w t m K ν read post :=
  {c with distribution := fun s h => (c.distribution s h).trans e}

end LinftySVP.Layered.Main.Impl.Grid.RunLink
