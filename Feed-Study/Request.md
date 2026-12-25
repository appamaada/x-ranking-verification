# Request for my ranked For You data

Use [X’s account data form](https://help.x.com/en/forms/privacy/request-account-info/me) and select **I need access to my X data**. This is a draft. The account holder must review the declaration before submitting. X [accepts requests for additional information](https://help.x.com/en/managing-your-account/accessing-your-x-data) from people in the EU or EFTA. It may not retain or release the fields below.

> I’d like to study how often the same author appears in my own ranked For You timeline. Is there an authorized, read-only way to obtain the first 105 organic posts in each of my next 100 qualifying For You sessions, in the order shown to me?
>
> If only historical records are available, please provide equivalent data for my 100 most recent qualifying sessions, with the time range and the number of shorter sessions excluded, if available.
>
> I need only a session code, UTC start time, timeline type, one-based position and an anonymous author code that stays consistent within each session. If possible, please use CSV with columns `snapshot,started_utc,feed,rank,author`. I don’t need tweet text, links, handles, personal identifiers, private messages, or internal scores.
>
> Please keep sessions separate. A session starts when a fresh ranked feed opens or refreshes. Scrolling continues the same session. Please indicate whether the recorded order reflects what was shown, served or viewed, and whether it includes conversation expansions or other inserted items.

The [documented home timeline endpoint](https://docs.x.com/x-api/posts/timelines/introduction) omits algorithmic ranking. [X’s automation rules](https://help.x.com/en/rules-and-policies/x-automation) warn of suspension for scripting the website. No website automation, login or account access is part of this study.
